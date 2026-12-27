/-
Copyright 2026 洪浩淼 (Hong Haomiao).
Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open scoped Finset

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open Filter Real
open scoped EuclideanGeometry Topology

namespace Erdos1085

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` points in
`ℝ^d` make. -/
noncomputable def f (d n : ℕ) : ℕ := ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n), unitDistNum s

section

/-! ### Part 1: Solutions to `a² + b² + c² = -1` in `ZMod p` for odd primes `p` -/

private lemma card_sq_eq_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    (#(Finset.univ.filter fun u : ZMod p => u ^ 2 = x) : ℤ) =
      quadraticChar (ZMod p) x + 1 := by
  have h := legendreSym.card_sqrts p hp2 (x.val : ℤ)
  have hcast : ((x.val : ℤ) : ZMod p) = x := by
    simp
  have hleg : legendreSym p (x.val : ℤ) = quadraticChar (ZMod p) x := by
    rw [legendreSym, hcast]
  rw [hleg] at h
  have hset : {u : ZMod p | u ^ 2 = ((x.val : ℤ) : ZMod p)}.toFinset =
      Finset.univ.filter (fun u : ZMod p => u ^ 2 = x) := by
    ext u
    simp
  rw [← hset]
  exact h

private lemma ringChar_zmod_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

private lemma sum_quadraticChar_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
  quadraticChar_sum_zero (ringChar_zmod_ne_two p hp2)

private lemma sum_quadraticChar_sub_left (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (c - x) = 0 := by
  have h := Equiv.sum_comp (Equiv.subLeft c) (fun y => quadraticChar (ZMod p) y)
  change ∑ x : ZMod p, quadraticChar (ZMod p) (c - x) = ∑ x : ZMod p, quadraticChar (ZMod p) x at h
  rw [h]
  exact sum_quadraticChar_zmod p hp2

private lemma jacobi_sum_zero (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (0 - x) =
      ((p : ℤ) - 1) * quadraticChar (ZMod p) (-1) := by
  have h1 : ∀ x : ZMod p,
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) (0 - x) =
        if x = 0 then 0 else quadraticChar (ZMod p) (-1) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, zero_sub]
      have hneg : -x = (-1 : ZMod p) * x := by ring
      rw [hneg, map_mul]
      have hsq : quadraticChar (ZMod p) x ^ 2 = 1 := quadraticChar_sq_one hx
      calc
        quadraticChar (ZMod p) x * (quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) x)
            = quadraticChar (ZMod p) (-1) * (quadraticChar (ZMod p) x ^ 2) := by ring
        _ = quadraticChar (ZMod p) (-1) := by rw [hsq, mul_one]
  simp_rw [h1]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    have h0 : (Finset.univ.filter (fun x : ZMod p => x ≠ 0)) = Finset.univ.erase 0 := by
      ext x; simp
    rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [hcard, Nat.cast_sub hp1, Nat.cast_one]

private lemma jacobi_sum_of_ne_zero (p : ℕ) [Fact p.Prime] {s : ZMod p} (hs : s ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (s - x) =
      ∑ u : ZMod p, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (1 - u) := by
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ s hs
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  change quadraticChar (ZMod p) (s * u) * quadraticChar (ZMod p) (s - s * u) = _
  have hsub : s - s * u = s * (1 - u) := by ring
  rw [hsub, map_mul, map_mul]
  have hsq : quadraticChar (ZMod p) s ^ 2 = 1 := quadraticChar_sq_one hs
  calc
    quadraticChar (ZMod p) s * quadraticChar (ZMod p) u *
        (quadraticChar (ZMod p) s * quadraticChar (ZMod p) (1 - u))
        = quadraticChar (ZMod p) s ^ 2 *
            (quadraticChar (ZMod p) u * quadraticChar (ZMod p) (1 - u)) := by ring
    _ = quadraticChar (ZMod p) u * quadraticChar (ZMod p) (1 - u) := by rw [hsq, one_mul]

private lemma jacobi_sum_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ u : ZMod p, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (1 - u) =
      -quadraticChar (ZMod p) (-1) := by
  let J : ZMod p → ℤ := fun s =>
    ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (s - x)
  have htot : ∑ s : ZMod p, J s = 0 := by
    dsimp [J]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum]
    have hshift : ∑ s : ZMod p, quadraticChar (ZMod p) (s - x) = 0 := by
      have h := Equiv.sum_comp (Equiv.subRight x) (fun y => quadraticChar (ZMod p) y)
      change ∑ s : ZMod p, quadraticChar (ZMod p) (s - x) =
        ∑ y : ZMod p, quadraticChar (ZMod p) y at h
      rw [h]
      exact sum_quadraticChar_zmod p hp2
    rw [hshift, mul_zero]
  have hsplit : ∑ s : ZMod p, J s = J 0 + ∑ s ∈ Finset.univ.erase (0 : ZMod p), J s := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod p), J s = ((p : ℤ) - 1) * J 1 := by
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod p), J s =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod p), J 1 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      exact jacobi_sum_of_ne_zero p (Finset.ne_of_mem_erase hs)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hJ0 : J 0 = ((p : ℤ) - 1) * quadraticChar (ZMod p) (-1) := jacobi_sum_zero p
  have hmul : ((p : ℤ) - 1) * (quadraticChar (ZMod p) (-1) + J 1) = 0 := by
    linarith [htot, hsplit, hrest, hJ0]
  have hp1 : ((p : ℤ) - 1) ≠ 0 := by
    have : 1 < p := (Fact.out : p.Prime).one_lt
    omega
  have hsum0 : quadraticChar (ZMod p) (-1) + J 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hp1
  linarith

private lemma triple_quadraticChar_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, ∑ y : ZMod p,
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) y *
        quadraticChar (ZMod p) (-1 - x - y) = (p : ℤ) := by
  let χ := quadraticChar (ZMod p)
  have hrewrite :
      ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y * χ (-1 - x - y) =
        ∑ s : ZMod p, χ (-1 - s) * (∑ x : ZMod p, χ x * χ (s - x)) := by
    trans (∑ x : ZMod p, ∑ s : ZMod p, χ x * χ (s - x) * χ (-1 - s))
    · refine Finset.sum_congr rfl fun x _ => ?_
      have h := Equiv.sum_comp (Equiv.subRight x) (fun y => χ x * χ y * χ (-1 - x - y))
      rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      change χ x * χ (s - x) * χ (-1 - x - (s - x)) = _
      have h1 : -1 - x - (s - x) = -1 - s := by ring
      rw [h1]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrewrite, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : χ (-1 - 0) * (∑ x : ZMod p, χ x * χ (0 - x)) = (p : ℤ) - 1 := by
    rw [sub_zero, jacobi_sum_zero p]
    have hneg1 : (-1 : ZMod p) ≠ 0 := by
      intro h
      have : (1 : ZMod p) = 0 := neg_eq_zero.mp h
      exact one_ne_zero this
    have hsq : χ (-1) ^ 2 = 1 := quadraticChar_sq_one hneg1
    calc
      χ (-1) * (((p : ℤ) - 1) * χ (-1)) = ((p : ℤ) - 1) * χ (-1) ^ 2 := by ring
      _ = (p : ℤ) - 1 := by rw [hsq, mul_one]
  have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod p),
      χ (-1 - s) * (∑ x : ZMod p, χ x * χ (s - x)) = 1 := by
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod p),
        χ (-1 - s) * (∑ x : ZMod p, χ x * χ (s - x)) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), χ (-1 - s) * (-χ (-1)) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [jacobi_sum_of_ne_zero p (Finset.ne_of_mem_erase hs), jacobi_sum_one p hp2]
    rw [hcongr, ← Finset.sum_mul]
    have hsum_all : ∑ s : ZMod p, χ (-1 - s) = 0 := sum_quadraticChar_sub_left p hp2 (-1)
    have hsum_erase : ∑ s ∈ Finset.univ.erase (0 : ZMod p), χ (-1 - s) = -χ (-1) := by
      have := Finset.add_sum_erase Finset.univ (fun s : ZMod p => χ (-1 - s)) (Finset.mem_univ 0)
      rw [hsum_all, sub_zero] at this
      linarith
    rw [hsum_erase]
    have hneg1 : (-1 : ZMod p) ≠ 0 := by
      intro h; exact one_ne_zero (neg_eq_zero.mp h)
    have hsq : χ (-1) ^ 2 = 1 := quadraticChar_sq_one hneg1
    calc
      -χ (-1) * -χ (-1) = χ (-1) ^ 2 := by ring
      _ = 1 := hsq
  linarith

/-- Number of solutions to `a² + b² + c² = -1` in `(ZMod m)³`. -/
private def solCount (m : ℕ) [NeZero m] : ℕ :=
  #(Finset.univ.filter fun t : ZMod m × ZMod m × ZMod m =>
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = -1)

private lemma solCount_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    solCount p = p ^ 2 + p := by
  have hcast : (solCount p : ℤ) = (p : ℤ) ^ 2 + p := by
    have hcard : (solCount p : ℤ) =
        ∑ x : ZMod p, ∑ y : ZMod p,
          (#(Finset.univ.filter fun u : ZMod p => u ^ 2 = x) : ℤ) *
          (#(Finset.univ.filter fun v : ZMod p => v ^ 2 = y) : ℤ) *
          (#(Finset.univ.filter fun w : ZMod p => w ^ 2 = -1 - x - y) : ℤ) := by
      dsimp [solCount]
      have hnat :
          #(Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
            t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = -1) =
          ∑ x : ZMod p, ∑ y : ZMod p,
            #(Finset.univ.filter fun u : ZMod p => u ^ 2 = x) *
            #(Finset.univ.filter fun v : ZMod p => v ^ 2 = y) *
            #(Finset.univ.filter fun w : ZMod p => w ^ 2 = -1 - x - y) := by
        rw [Finset.card_filter]
        trans (∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p,
            if u ^ 2 + v ^ 2 + w ^ 2 = -1 then 1 else 0)
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
        · trans (∑ x : ZMod p, ∑ y : ZMod p,
              ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = x),
              ∑ v ∈ Finset.univ.filter (fun v : ZMod p => v ^ 2 = y),
              ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = -1 - x - y), 1)
          · have h1 : ∀ u v : ZMod p,
                ∑ w : ZMod p, (if u ^ 2 + v ^ 2 + w ^ 2 = -1 then 1 else 0) =
                  ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = -1 - u ^ 2 - v ^ 2), 1 := by
              intro u v
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ => ?_
              have heq : (u ^ 2 + v ^ 2 + w ^ 2 = -1) ↔ (w ^ 2 = -1 - u ^ 2 - v ^ 2) := by
                constructor <;> intro h <;> linear_combination h
              simp [heq]
            simp_rw [h1]
            have hfib : ∀ (f : ZMod p → ℕ),
                ∑ u : ZMod p, f (u ^ 2) =
                  ∑ x : ZMod p, ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = x), f x := by
              intro f
              rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun u : ZMod p => u ^ 2)]
              refine Finset.sum_congr rfl fun x _ => ?_
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [(Finset.mem_filter.mp hu).2]
            trans (∑ x : ZMod p, ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = x),
              ∑ v : ZMod p, ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = -1 - x - v ^ 2), 1)
            · exact hfib (fun a => ∑ v : ZMod p,
                ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = -1 - a - v ^ 2), 1)
            · refine Finset.sum_congr rfl fun x _ => ?_
              trans (∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = x),
                ∑ y : ZMod p, ∑ v ∈ Finset.univ.filter (fun v : ZMod p => v ^ 2 = y),
                ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = -1 - x - y), 1)
              · refine Finset.sum_congr rfl fun u _ => ?_
                exact hfib (fun y =>
                  ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = -1 - x - y), 1)
              · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp [mul_assoc]
      exact_mod_cast hnat
    rw [hcard]
    simp_rw [card_sq_eq_zmod p hp2]
    let χ := quadraticChar (ZMod p)
    have hexpand : ∀ x y : ZMod p,
        (quadraticChar (ZMod p) x + 1) * (quadraticChar (ZMod p) y + 1) *
          (quadraticChar (ZMod p) (-1 - x - y) + 1) =
          1 + χ x + χ y + χ (-1 - x - y) +
            χ x * χ y + χ x * χ (-1 - x - y) + χ y * χ (-1 - x - y) +
            χ x * χ y * χ (-1 - x - y) := fun x y => by dsimp [χ]; ring
    simp_rw [hexpand]
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ _x : ZMod p, ∑ _y : ZMod p, (1 : ℤ) = (p : ℤ) ^ 2 := by
      simp [ZMod.card, sq]
    have hx : ∑ x : ZMod p, ∑ _y : ZMod p, χ x = 0 := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      rw [sum_quadraticChar_zmod p hp2, mul_zero]
    have hy : ∑ _x : ZMod p, ∑ y : ZMod p, χ y = 0 := by
      simp only [χ, sum_quadraticChar_zmod p hp2, Finset.sum_const_zero]
    have hz : ∑ x : ZMod p, ∑ y : ZMod p, χ (-1 - x - y) = 0 := by
      refine Finset.sum_eq_zero fun x _ => sum_quadraticChar_sub_left p hp2 (-1 - x)
    have hxy : ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y = 0 := by
      refine Finset.sum_eq_zero fun x _ => by
        rw [← Finset.mul_sum, sum_quadraticChar_zmod p hp2, mul_zero]
    have hxz : ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ (-1 - x - y) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by
        rw [← Finset.mul_sum, sum_quadraticChar_sub_left p hp2 (-1 - x), mul_zero]
    have hyz : ∑ x : ZMod p, ∑ y : ZMod p, χ y * χ (-1 - x - y) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => by
        have hsub : ∀ x : ZMod p, -1 - x - y = (-1 - y) - x := fun x => by ring
        simp_rw [hsub]
        rw [← Finset.mul_sum, sum_quadraticChar_sub_left p hp2 (-1 - y), mul_zero]
    have hxyz : ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y * χ (-1 - x - y) = (p : ℤ) :=
      triple_quadraticChar_sum p hp2
    linarith
  exact_mod_cast hcast

/-! ### Part 2: Multiplicativity via Chinese Remainder Theorem -/

private lemma solCount_mul {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n) :
    solCount (m * n) = solCount m * solCount n := by
  dsimp [solCount]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  let φ : (ZMod (m * n) × ZMod (m * n) × ZMod (m * n)) ≃
      (ZMod m × ZMod m × ZMod m) × (ZMod n × ZMod n × ZMod n) :=
    { toFun := fun t => ((e t.1).1, (e t.2.1).1, (e t.2.2).1) |> fun a =>
        (a, ((e t.1).2, (e t.2.1).2, (e t.2.2).2))
      invFun := fun p =>
        (e.symm (p.1.1, p.2.1), e.symm (p.1.2.1, p.2.2.1), e.symm (p.1.2.2, p.2.2.2))
      left_inv := fun t => by simp
      right_inv := fun p => by simp }
  rw [← Finset.card_product]
  refine Finset.card_bij (fun t _ => φ t) ?_ ?_ ?_
  · intro t ht
    have hcond : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = -1 := (Finset.mem_filter.mp ht).2
    have he := congrArg e hcond
    simp only [map_add, map_pow, map_neg, map_one] at he
    rw [Finset.mem_product]
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrArg Prod.fst he
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrArg Prod.snd he
  · intro t₁ _ t₂ _ h
    exact φ.injective h
  · intro p hp
    rw [Finset.mem_product] at hp
    have h1 : p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2 = -1 := (Finset.mem_filter.mp hp.1).2
    have h2 : p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = -1 := (Finset.mem_filter.mp hp.2).2
    refine ⟨φ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply p⟩
    apply e.injective
    simp only [map_add, map_pow, map_neg, map_one, φ, Equiv.coe_fn_symm_mk,
      RingEquiv.apply_symm_apply]
    exact Prod.ext h1 h2

private def oddPrimes (y : ℕ) : Finset ℕ :=
  (Finset.Icc 3 y).filter Nat.Prime

private lemma solCount_prod_oddPrimes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    [hpos : NeZero (∏ p ∈ S, p)] :
    solCount (∏ p ∈ S, p) = ∏ p ∈ S, (p ^ 2 + p) := by
  classical
  revert hpos
  induction S using Finset.induction with
  | empty =>
    intro _
    have h1 : solCount (∏ p ∈ (∅ : Finset ℕ), p) = solCount 1 := by congr 1
    rw [h1, Finset.prod_empty, solCount]
    have hfilt : (Finset.univ.filter fun t : ZMod 1 × ZMod 1 × ZMod 1 =>
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = -1) = Finset.univ := by
      ext t
      simp [Subsingleton.elim (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) (-1 : ZMod 1)]
    rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    norm_num
  | @insert p s hp ih =>
    intro hpos
    have hp_pr : p.Prime := (hS p (Finset.mem_insert_self _ _)).1
    have hp_ne2 : p ≠ 2 := (hS p (Finset.mem_insert_self _ _)).2
    have hs_pr : ∀ q ∈ s, q.Prime ∧ q ≠ 2 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := (hs_pr q hq).1
      exact (hp_pr.coprime_iff_not_dvd).mpr fun hdvd => by
        have hqp : q = p := (hq_pr.dvd_iff_eq hp_pr.ne_one).mp hdvd
        exact hp (hqp ▸ hq)
    have : Fact p.Prime := ⟨hp_pr⟩
    have : NeZero (∏ q ∈ s, q) :=
      ⟨ne_of_gt (Finset.prod_pos fun q hq => (hs_pr q hq).1.pos)⟩
    have hins : ∏ q ∈ insert p s, q = p * ∏ q ∈ s, q := Finset.prod_insert hp
    have hmul : solCount (∏ q ∈ insert p s, q) = solCount (p * ∏ q ∈ s, q) := by
      congr 1
    rw [hmul, solCount_mul hcop, Finset.prod_insert hp, ih hs_pr, solCount_prime p hp_ne2]

private lemma prod_oddPrimes_le_four_pow (y : ℕ) :
    ∏ p ∈ oddPrimes y, p ≤ 4 ^ y := by
  have hsub : oddPrimes y ⊆ (Finset.range (y + 1)).filter Nat.Prime := by
    intro p hp
    rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2⟩
  have hle : ∏ p ∈ oddPrimes y, p ≤ ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_lt.le
  exact hle.trans (primorial_le_four_pow y)

/-! ### Part 3: Elementary lower bound on `∏_{3 ≤ p ≤ y} (1 + 1/p)` -/

private lemma exists_squarefree_mul_sq (m : ℕ) (hm : 1 ≤ m) :
    ∃ s k : ℕ, Squarefree s ∧ 1 ≤ k ∧ m = s * k ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hsf : Squarefree m
    · exact ⟨m, 1, hsf, le_rfl, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hp2⟩ := hsf
      obtain ⟨r, hr⟩ := hp2
      have hp_pos : 0 < p := hp.pos
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        rw [this, mul_zero] at hr
        omega
      have hr_lt : r < m := by
        have hp2_gt : 1 < p * p := by nlinarith [hp.two_le]
        nlinarith
      obtain ⟨s, k, hsf_s, hk, hrs⟩ := ih r hr_lt hr_pos
      refine ⟨s, p * k, hsf_s, by nlinarith [hp.two_le], ?_⟩
      rw [hr, hrs]
      ring

private lemma sum_inv_sq_le_two (y : ℕ) :
    ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction y with
  | zero =>
    simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hsub : ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤
          2 - (1 : ℝ) / (n + 1 : ℝ) := by
        clear ih
        induction n with
        | zero => simp at hn
        | succ m ihm =>
          by_cases hm : m = 0
          · subst hm
            have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
            rw [hI]
            norm_num
          · have hprev := ihm hm
            have hsplit : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
            have hstep : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤
                (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((m : ℝ) + 2) := by
              rw [div_sub_div _ _ (ne_of_gt hm1) (ne_of_gt hm2),
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            push_cast at hprev ⊢
            have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
            rw [h2]
            linarith [hprev, hstep]
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith

private lemma harmonic_ge_log (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
  have h1 : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [← Real.log_div (by positivity) (ne_of_gt hkpos)]
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      push_cast; field_simp
    rw [hdiv]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (k : ℝ) by positivity)
    linarith
  have hstrong : ∀ M : ℕ, Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ r ihr =>
      have hsp : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have hs := h1 (r + 1) (by omega)
      linarith
  have hle : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast Nat.le_succ N)
  exact hle.trans (hstrong N)

private lemma odd_harmonic_ge_half_log (y : ℕ) (hy : 3 ≤ y) :
    (1 / 2 : ℝ) * Real.log (y : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (m : ℝ) := by
  have hdom : ∑ m ∈ Finset.Icc 1 y, (1 : ℝ) / (m : ℝ) ≤
      2 * ∑ m ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (m : ℝ) := by
    have hsplit : ∑ m ∈ Finset.Icc 1 y, (1 : ℝ) / (m : ℝ) =
        ∑ m ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (m : ℝ) +
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => ¬ Odd m), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have heven : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => ¬ Odd m), (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (m : ℝ) := by
      let E := (Finset.Icc 1 y).filter (fun m => ¬ Odd m)
      have hge2 : ∀ m ∈ E, 2 ≤ m := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        have hev : Even m := Nat.not_odd_iff_even.mp hm.2
        obtain ⟨t, ht⟩ := hev
        omega
      calc
        ∑ m ∈ E, (1 : ℝ) / (m : ℝ)
            ≤ ∑ m ∈ E, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm2 := hge2 m hm
              have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
              have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
              exact one_div_le_one_div_of_le hpos hle
        _ = ∑ k ∈ E.image (fun m : ℕ => m - 1), (1 : ℝ) / (k : ℝ) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              dsimp only at hab
              have ha2 := hge2 a ha
              have hb2 := hge2 b hb
              omega
        _ ≤ ∑ k ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (k : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro k hk
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
              have hm2 := hge2 m hm
              rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hm.2
              exact ⟨t - 1, by omega⟩
    linarith
  have hlog := harmonic_ge_log y (by omega)
  linarith

private lemma prod_one_add_inv_ge (y : ℕ) (hy : 3 ≤ y) :
    (1 / 4 : ℝ) * Real.log (y : ℝ) ≤
      ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) := by
  have h1 : ∑ m ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (m : ℝ) ≤
      (∑ S ∈ (oddPrimes y).powerset, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) *
        (∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / (k : ℝ) ^ 2) := by
    rw [Finset.sum_mul_sum]
    have hmap : ∀ m ∈ (Finset.Icc 1 y).filter Odd,
        ∃ x ∈ (oddPrimes y).powerset ×ˢ Finset.Icc 1 y,
          (1 : ℝ) / (m : ℝ) = (1 : ℝ) / ((∏ p ∈ x.1, p : ℕ) : ℝ) * ((1 : ℝ) / (x.2 : ℝ) ^ 2) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmy⟩, hmodd⟩ := hm
      obtain ⟨s, k, hsf, hk1, hms⟩ := exists_squarefree_mul_sq m hm1
      have hs_pos : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · rw [zero_mul] at hms; omega
        · exact hpos
      have hs_odd : Odd s := by
        rcases Nat.even_or_odd s with ⟨t, ht⟩ | ho
        · exfalso
          have : Even m := ⟨t * k ^ 2, by rw [hms, ht]; ring⟩
          exact (Nat.not_even_iff_odd.mpr hmodd) this
        · exact ho
      have hk2_ge : 1 ≤ k ^ 2 := by nlinarith
      have hs_le : s ≤ y := by nlinarith
      have hk_le : k ≤ y := by nlinarith
      let S := s.primeFactors
      have hS_sub : S ⊆ oddPrimes y := by
        intro p hp
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
        have hp_ne2 : p ≠ 2 := by
          intro h2; subst h2
          have : Even s := even_iff_two_dvd.mpr hp_dvd
          exact (Nat.not_even_iff_odd.mpr hs_odd) this
        have hp_ge3 : 3 ≤ p := by have := hp_pr.two_le; omega
        have hp_le : p ≤ y := (Nat.le_of_dvd (by omega) hp_dvd).trans hs_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, hp_le⟩, hp_pr⟩
      have hS_prod : ∏ p ∈ S, p = s := Nat.prod_primeFactors_of_squarefree hsf
      refine ⟨(S, k), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS_sub,
        Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩, ?_⟩
      rw [hS_prod, hms]
      push_cast
      ring
    choose g hg_mem hg_eq using hmap
    have hg_inj : ∀ m₁ (hm₁ : m₁ ∈ (Finset.Icc 1 y).filter Odd)
        m₂ (hm₂ : m₂ ∈ (Finset.Icc 1 y).filter Odd),
        g m₁ hm₁ = g m₂ hm₂ → m₁ = m₂ := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := hg_eq m₁ hm₁
      have h2 := hg_eq m₂ hm₂
      rw [heq] at h1
      have hrec : (1 : ℝ) / (m₁ : ℝ) = (1 : ℝ) / (m₂ : ℝ) := h1.trans h2.symm
      have : (m₁ : ℝ) = (m₂ : ℝ) := by
        rw [one_div, one_div, inv_inj] at hrec
        exact hrec
      exact_mod_cast this
    calc
      ∑ m ∈ (Finset.Icc 1 y).filter Odd, (1 : ℝ) / (m : ℝ)
          = ∑ m ∈ ((Finset.Icc 1 y).filter Odd).attach, (1 : ℝ) / (m.1 : ℝ) := by
            rw [← Finset.sum_attach (s := (Finset.Icc 1 y).filter Odd)
              (f := fun m => (1 : ℝ) / (m : ℝ))]
      _ = ∑ m ∈ ((Finset.Icc 1 y).filter Odd).attach,
            (1 : ℝ) / ((∏ p ∈ (g m.1 m.2).1, p : ℕ) : ℝ) * ((1 : ℝ) / ((g m.1 m.2).2 : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun m _ => hg_eq m.1 m.2
      _ = ∑ x ∈ ((Finset.Icc 1 y).filter Odd).attach.image (fun m => g m.1 m.2),
            (1 : ℝ) / ((∏ p ∈ x.1, p : ℕ) : ℝ) * ((1 : ℝ) / (x.2 : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact Subtype.ext (hg_inj a.1 a.2 b.1 b.2 hab)
      _ ≤ ∑ x ∈ (oddPrimes y).powerset ×ˢ Finset.Icc 1 y,
            (1 : ℝ) / ((∏ p ∈ x.1, p : ℕ) : ℝ) * ((1 : ℝ) / (x.2 : ℝ) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro x hx
            obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
            exact hg_mem m.1 m.2
      _ = ∑ i ∈ (oddPrimes y).powerset, ∑ j ∈ Finset.Icc 1 y,
            (1 : ℝ) / ((∏ p ∈ i, p : ℕ) : ℝ) * ((1 : ℝ) / (j : ℝ) ^ 2) := by
            rw [← Finset.sum_product']
  have hprod : ∑ S ∈ (oddPrimes y).powerset, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hprod] at h1
  have h2 := sum_inv_sq_le_two y
  have h3 := odd_harmonic_ge_half_log y hy
  have hprod_nonneg : 0 ≤ ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  nlinarith

/-! ### Part 4: Pigeonhole for `r₃⁺(R)` -/

private lemma card_mod_solutions_box (q Q : ℕ) [NeZero Q] :
    ((Finset.range (q * Q) ×ˢ Finset.range (q * Q) ×ˢ Finset.range (q * Q)).filter fun t =>
      ((t.1 : ZMod Q) ^ 2 + (t.2.1 : ZMod Q) ^ 2 + (t.2.2 : ZMod Q) ^ 2 = -1)).card =
      q ^ 3 * solCount Q := by
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  let box := Finset.range (q * Q) ×ˢ Finset.range (q * Q) ×ˢ Finset.range (q * Q)
  let idx := (Finset.range q ×ˢ Finset.range q ×ˢ Finset.range q) ×ˢ
    (Finset.univ.filter fun t : ZMod Q × ZMod Q × ZMod Q =>
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = -1)
  have hidx_card : idx.card = q ^ 3 * solCount Q := by
    simp [idx, solCount, pow_three, mul_assoc]
  rw [← hidx_card]
  refine Finset.card_bij
    (fun t _ => (((t.1 / Q, t.2.1 / Q, t.2.2 / Q),
      ((t.1 : ZMod Q), (t.2.1 : ZMod Q), (t.2.2 : ZMod Q))))) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨hbox, hmod⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hbox
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.div_lt_of_lt_mul (by linarith),
      Nat.div_lt_of_lt_mul (by linarith)⟩
  · intro t₁ _ t₂ _ heq
    have hdiv1 : t₁.1 / Q = t₂.1 / Q := congrArg (fun x => x.1.1) heq
    have hdiv2 : t₁.2.1 / Q = t₂.2.1 / Q := congrArg (fun x => x.1.2.1) heq
    have hdiv3 : t₁.2.2 / Q = t₂.2.2 / Q := congrArg (fun x => x.1.2.2) heq
    have hmod1 : t₁.1 % Q = t₂.1 % Q := by
      have h := congrArg (fun x => x.2.1.val) heq
      simpa [ZMod.val_natCast] using h
    have hmod2 : t₁.2.1 % Q = t₂.2.1 % Q := by
      have h := congrArg (fun x => x.2.2.1.val) heq
      simpa [ZMod.val_natCast] using h
    have hmod3 : t₁.2.2 % Q = t₂.2.2 % Q := by
      have h := congrArg (fun x => x.2.2.2.val) heq
      simpa [ZMod.val_natCast] using h
    have e1 : t₁.1 = t₂.1 := by
      rw [← Nat.div_add_mod t₁.1 Q, ← Nat.div_add_mod t₂.1 Q, hdiv1, hmod1]
    have e2 : t₁.2.1 = t₂.2.1 := by
      rw [← Nat.div_add_mod t₁.2.1 Q, ← Nat.div_add_mod t₂.2.1 Q, hdiv2, hmod2]
    have e3 : t₁.2.2 = t₂.2.2 := by
      rw [← Nat.div_add_mod t₁.2.2 Q, ← Nat.div_add_mod t₂.2.2 Q, hdiv3, hmod3]
    exact Prod.ext e1 (Prod.ext e2 e3)
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hquot, hrem⟩ := hp
    simp only [Finset.mem_product, Finset.mem_range] at hquot
    have hcond := (Finset.mem_filter.mp hrem).2
    let a := p.1.1 * Q + p.2.1.val
    let b := p.1.2.1 * Q + p.2.2.1.val
    let c := p.1.2.2 * Q + p.2.2.2.val
    have ha_lt : a < q * Q := by
      dsimp only [a]
      have := ZMod.val_lt p.2.1
      nlinarith [hquot.1]
    have hb_lt : b < q * Q := by
      dsimp only [b]
      have := ZMod.val_lt p.2.2.1
      nlinarith [hquot.2.1]
    have hc_lt : c < q * Q := by
      dsimp only [c]
      have := ZMod.val_lt p.2.2.2
      nlinarith [hquot.2.2]
    have ha_z : (a : ZMod Q) = p.2.1 := by simp [a]
    have hb_z : (b : ZMod Q) = p.2.2.1 := by simp [b]
    have hc_z : (c : ZMod Q) = p.2.2.2 := by simp [c]
    refine ⟨(a, b, c), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨ha_lt, hb_lt, hc_lt⟩
      · rw [ha_z, hb_z, hc_z]; exact hcond
    · have ha_d : a / Q = p.1.1 := by
        dsimp only [a]
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt (ZMod.val_lt _), add_zero]
      have hb_d : b / Q = p.1.2.1 := by
        dsimp only [b]
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt (ZMod.val_lt _), add_zero]
      have hc_d : c / Q = p.1.2.2 := by
        dsimp only [c]
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt (ZMod.val_lt _), add_zero]
      ext <;> simp [ha_d, hb_d, hc_d, ha_z, hb_z, hc_z]

private lemma exists_good_radius (L : ℕ) (hL : 128 ≤ L) :
    ∃ R : ℕ, 1 ≤ R ∧
      ((L : ℝ) / 32) * Real.log (Nat.log 4 (L / 2) : ℝ) ≤
        (#((Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
          fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R) : ℝ) := by
  set y := Nat.log 4 (L / 2) with hy_def
  have hy3 : 3 ≤ y := by
    rw [hy_def]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  set Q := ∏ p ∈ oddPrimes y, p with hQ_def
  have hQ_le : Q ≤ L / 2 := by
    have h1 := prod_oddPrimes_le_four_pow y
    have h2 : 4 ^ y ≤ L / 2 := Nat.pow_log_le_self 4 (by omega)
    exact h1.trans h2
  have h3_mem : 3 ∈ oddPrimes y := by
    rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hy3⟩, by norm_num⟩
  have hQ_ge3 : 3 ≤ Q := by
    have hdvd : 3 ∣ Q := Finset.dvd_prod_of_mem _ h3_mem
    have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact Nat.le_of_dvd hQ_pos hdvd
  have : NeZero Q := ⟨by omega⟩
  set q := L / Q with hq_def
  have hq_ge2 : 2 ≤ q := by
    rw [hq_def, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hqQ_le : q * Q ≤ L := Nat.div_mul_le_self L Q
  have hqQ_ge : L / 2 ≤ q * Q := by
    have hmod := Nat.div_add_mod L Q
    have hlt : L % Q < Q := Nat.mod_lt L (by omega)
    rw [← hq_def, mul_comm] at hmod
    omega
  let box := Finset.range (q * Q) ×ˢ Finset.range (q * Q) ×ˢ Finset.range (q * Q)
  let T := box.filter fun t =>
    ((t.1 : ZMod Q) ^ 2 + (t.2.1 : ZMod Q) ^ 2 + (t.2.2 : ZMod Q) ^ 2 = -1)
  have hT_card : T.card = q ^ 3 * solCount Q := card_mod_solutions_box q Q
  -- Image of T under r(a,b,c) = a^2 + b^2 + c^2 lies in {k * Q + (Q - 1) | k < 3 * q^2 * Q}
  let target := (Finset.range (3 * q ^ 2 * Q)).image (fun m => m * Q + (Q - 1))
  have htarget_card : target.card ≤ 3 * q ^ 2 * Q :=
    Finset.card_image_le.trans (by simp)
  have hmaps : ∀ t ∈ T, t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ∈ target := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨hbox, hmod⟩ := ht
    simp only [box, Finset.mem_product, Finset.mem_range] at hbox
    set R := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
    have hR_lt : R < 3 * (q * Q) ^ 2 := by
      have h1 : t.1 ^ 2 < (q * Q) ^ 2 := Nat.pow_lt_pow_left hbox.1 (by norm_num)
      have h2 : t.2.1 ^ 2 < (q * Q) ^ 2 := Nat.pow_lt_pow_left hbox.2.1 (by norm_num)
      have h3 : t.2.2 ^ 2 < (q * Q) ^ 2 := Nat.pow_lt_pow_left hbox.2.2 (by norm_num)
      omega
    have hR_zmod : (R : ZMod Q) = -1 := by
      simpa [R] using hmod
    have hR_mod : R % Q = Q - 1 := by
      have hcast_q1 : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      have h1 : ((R : ZMod Q).val) = ((Q - 1 : ℕ) : ZMod Q).val := by
        rw [hR_zmod, hcast_q1]
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at h1
      exact h1
    refine Finset.mem_image.mpr ⟨R / Q, Finset.mem_range.mpr ?_, ?_⟩
    · have : R < Q * (3 * q ^ 2 * Q) := by nlinarith
      exact Nat.div_lt_of_lt_mul this
    · have hdm := Nat.div_add_mod R Q
      rw [hR_mod] at hdm
      linarith
  have htarget_nonempty : target.Nonempty := by
    refine ⟨0 * Q + (Q - 1), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by positivity), rfl⟩⟩
  have hsum_fib : ∑ R ∈ target, (T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card =
      T.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ht, _⟩; exact ht
      · intro ht; exact ⟨t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2, hmaps t ht, ht, rfl⟩
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun t h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex : ∃ R ∈ target,
      (T.card : ℝ) ≤ (target.card : ℝ) *
        ((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ R ∈ target, ((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) *
        (target.card : ℝ) < ∑ _R ∈ target, (T.card : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty htarget_nonempty fun R hR => ?_
      linarith [hall R hR]
    rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hlt
    have hsum_real :
        ∑ R ∈ target, ((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) =
          (T.card : ℝ) := by
      exact_mod_cast hsum_fib
    rw [hsum_real] at hlt
    linarith
  obtain ⟨R, hR_mem, hR_bound⟩ := hex
  have hR_pos : 1 ≤ R := by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hR_mem
    omega
  refine ⟨R, hR_pos, ?_⟩
  have hsub_fib : T.filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R) ⊆
      (Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
        (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨?_, ht.2⟩
    have hbox := (Finset.mem_filter.mp ht.1).1
    simp only [box, Finset.mem_product, Finset.mem_range] at hbox ⊢
    exact ⟨lt_of_lt_of_le hbox.1 hqQ_le, lt_of_lt_of_le hbox.2.1 hqQ_le,
      lt_of_lt_of_le hbox.2.2 hqQ_le⟩
  have hfib_le : ((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) ≤
      (#((Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
        fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_fib
  have hsol : (solCount Q : ℝ) = (Q : ℝ) ^ 2 * ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) := by
    have : NeZero (∏ p ∈ oddPrimes y, p) := by rw [← hQ_def]; infer_instance
    have h1 := solCount_prod_oddPrimes (oddPrimes y) fun p hp => by
      rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.2, by omega⟩
    have h1' : solCount Q = ∏ p ∈ oddPrimes y, (p ^ 2 + p) := by
      have : solCount Q = solCount (∏ p ∈ oddPrimes y, p) := by congr 1
      exact this.trans h1
    rw [h1', Nat.cast_prod, hQ_def, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (p : ℝ) ≠ 0 := by
      have := (Finset.mem_filter.mp hp).2.pos
      positivity
    push_cast
    field_simp
  have hprod_lb := prod_one_add_inv_ge y hy3
  have htgt_le_real : (target.card : ℝ) ≤ 3 * (q : ℝ) ^ 2 * (Q : ℝ) := by
    exact_mod_cast htarget_card
  have hT_real : (T.card : ℝ) = (q : ℝ) ^ 3 * (Q : ℝ) ^ 2 *
      ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [hT_card]
    push_cast
    rw [hsol]
    ring
  have hqQ_real : (L : ℝ) / 2 - 1 ≤ (q : ℝ) * (Q : ℝ) := by
    have : L ≤ 2 * (q * Q) + 1 := by omega
    have hcast : (L : ℝ) ≤ 2 * ((q : ℝ) * (Q : ℝ)) + 1 := by exact_mod_cast this
    linarith
  have hlog_nonneg : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
  have hstep1 : ((q : ℝ) * (Q : ℝ) / 3) * ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) ≤
      ((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have h3 : (q : ℝ) ^ 3 * (Q : ℝ) ^ 2 * ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) ≤
        3 * (q : ℝ) ^ 2 * (Q : ℝ) *
          ((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) := by
      rw [← hT_real]
      exact hR_bound.trans (mul_le_mul_of_nonneg_right htgt_le_real (by positivity))
    have hfac : (q : ℝ) ^ 2 * (Q : ℝ) * ((q : ℝ) * (Q : ℝ) *
        ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ))) ≤
        (q : ℝ) ^ 2 * (Q : ℝ) * (((T.filter fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R).card : ℝ) * 3) := by
      linarith
    exact le_of_mul_le_mul_left hfac (mul_pos (pow_pos hq_pos 2) hQ_pos)
  have hstep2 : ((L : ℝ) / 32) * Real.log (y : ℝ) ≤
      ((q : ℝ) * (Q : ℝ) / 3) * ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) := by
    have hqQ_lb : (L : ℝ) / 8 ≤ (q : ℝ) * (Q : ℝ) / 3 := by
      have hLr : (128 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [hqQ_real]
    have hmul : ((L : ℝ) / 8) * ((1 / 4 : ℝ) * Real.log (y : ℝ)) ≤
        ((q : ℝ) * (Q : ℝ) / 3) * ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) :=
      mul_le_mul hqQ_lb hprod_lb (mul_nonneg (by norm_num) hlog_nonneg)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg Q)) (by norm_num))
    calc
      ((L : ℝ) / 32) * Real.log (y : ℝ) = ((L : ℝ) / 8) * ((1 / 4 : ℝ) * Real.log (y : ℝ)) := by ring
      _ ≤ ((q : ℝ) * (Q : ℝ) / 3) * ∏ p ∈ oddPrimes y, (1 + (1 : ℝ) / (p : ℝ)) := hmul
  exact hstep2.trans (hstep1.trans hfib_le)

/-! ### Part 5: 3D Rescaled Lattice Embedding and `f 3 n` Lower Bound -/

private lemma unitDistNum_le_choose_two {X : Type*} [MetricSpace X] (s : Finset X) :
    unitDistNum s ≤ (#s).choose 2 := by
  classical
  rw [unitDistNum, ← Sym2.card_image_offDiag]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
  rw [← Finset.image_diag_union_image_offDiag (s := s), Finset.mem_union] at hps
  rcases hps with h | h
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨-, rfl⟩ : _ ∧ x = y := Finset.mem_diag.mp hxy
    simp at hpd
  · exact h

private lemma unitDistNum_le_f (d n : ℕ) (s : Finset (ℝ^ d)) (hs : s.card = n) :
    unitDistNum s ≤ f d n := by
  have hbdd : BddAbove (Set.range fun t : Finset (ℝ^ d) => ⨆ (_ : t.card = n), unitDistNum t) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t.card = n
    · dsimp only
      rw [ciSup_pos ht]
      simpa [ht] using unitDistNum_le_choose_two t
    · dsimp only
      simp only [ciSup_of_empty, ht, Nat.bot_eq_zero, Nat.zero_le]
  have h1 : unitDistNum s ≤ ⨆ (_ : s.card = n), unitDistNum s := by
    rw [ciSup_pos hs]
  exact h1.trans (le_ciSup hbdd s)

private noncomputable def latticePt (R : ℕ) (t : ℕ × ℕ × ℕ) : ℝ^ 3 :=
  (1 / Real.sqrt (R : ℝ)) •
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)]

private lemma latticePt_injective {R : ℕ} (hR : 1 ≤ R) : Function.Injective (latticePt R) := by
  intro t₁ t₂ h
  have hsq : (0 : ℝ) < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < R))
  have hinv : (1 / Real.sqrt (R : ℝ)) ≠ 0 := by positivity
  have hsmul := smul_right_injective (ℝ^ 3) hinv h
  have hvec := (WithLp.equiv 2 (Fin 3 → ℝ)).symm.injective hsmul
  have h0 : (t₁.1 : ℝ) = (t₂.1 : ℝ) := congrFun hvec 0
  have h1 : (t₁.2.1 : ℝ) = (t₂.2.1 : ℝ) := congrFun hvec 1
  have h2 : (t₁.2.2 : ℝ) = (t₂.2.2 : ℝ) := congrFun hvec 2
  exact Prod.ext (by exact_mod_cast h0) (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))

private lemma dist_latticePt {R : ℕ} (hR : 1 ≤ R) (p d : ℕ × ℕ × ℕ)
    (hd : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = R) :
    dist (latticePt R p) (latticePt R (p.1 + d.1, p.2.1 + d.2.1, p.2.2 + d.2.2)) = 1 := by
  rw [dist_eq_norm, latticePt, latticePt, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3,
      ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)] -
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![((p.1 + d.1 : ℕ) : ℝ), ((p.2.1 + d.2.1 : ℕ) : ℝ), ((p.2.2 + d.2.2 : ℕ) : ℝ)]) i‖ ^ 2 =
      (R : ℝ) := by
    rw [Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change ((p.1 : ℝ) - ((p.1 + d.1 : ℕ) : ℝ)) ^ 2 +
        ((p.2.1 : ℝ) - ((p.2.1 + d.2.1 : ℕ) : ℝ)) ^ 2 +
        ((p.2.2 : ℝ) - ((p.2.2 + d.2.2 : ℕ) : ℝ)) ^ 2 = (R : ℝ)
    have hd_real : ((d.1 : ℝ) ^ 2 + (d.2.1 : ℝ) ^ 2 + (d.2.2 : ℝ) ^ 2) = (R : ℝ) := by
      exact_mod_cast hd
    push_cast
    linarith
  rw [hsum]
  have hsq : Real.sqrt (R : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < R)))
  field_simp

private lemma f_three_lower_bound_of_cube (n k : ℕ) (hk : 256 ≤ k) (hkn : k ^ 3 ≤ n) :
    (((k / 2 : ℕ) : ℝ) ^ 3 * (((k / 2 : ℕ) : ℝ) / 32 * Real.log (Nat.log 4 ((k / 2) / 2) : ℝ))) ≤
      (f 3 n : ℝ) := by
  set L := k / 2 with hL_def
  have hL : 128 ≤ L := by omega
  obtain ⟨R, hR, hW_lb⟩ := exists_good_radius L hL
  set W := (Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
    fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R
  let cube := Finset.range k ×ˢ Finset.range k ×ˢ Finset.range k
  let Lat : Finset (ℝ^ 3) := cube.image (latticePt R)
  have hLat_card : Lat.card = k ^ 3 := by
    rw [Finset.card_image_of_injective _ (latticePt_injective hR)]
    simp [cube, pow_three]
  let padIdx := Finset.range (n - k ^ 3)
  let padPt : ℕ → ℝ^ 3 := fun t => latticePt R (k + t, 0, 0)
  let Pad : Finset (ℝ^ 3) := padIdx.image padPt
  have hPad_card : Pad.card = n - k ^ 3 := by
    rw [Finset.card_image_of_injective]
    · simp [padIdx]
    · intro a b hab
      have := latticePt_injective hR hab
      have : k + a = k + b := congrArg Prod.fst this
      omega
  have hdisj : Disjoint Lat Pad := by
    rw [Finset.disjoint_left]
    intro x hxL hxP
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hxP
    have heq := latticePt_injective hR hm
    have h1 : k + m = t.1 := congrArg Prod.fst heq
    have ht1 : t.1 < k := (Finset.mem_range.mp (Finset.mem_product.mp ht).1)
    omega
  let S := Lat ∪ Pad
  have hS_card : S.card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hLat_card, hPad_card]
    omega
  let halfCube := Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L
  let pairs := halfCube ×ˢ W
  have hpairs_le : pairs.card ≤ unitDistNum S := by
    dsimp [unitDistNum]
    refine Finset.card_le_card_of_injOn
      (fun pd => s(latticePt R pd.1,
        latticePt R (pd.1.1 + pd.2.1, pd.1.2.1 + pd.2.2.1, pd.1.2.2 + pd.2.2.2))) ?_ ?_
    · intro pd hpd
      dsimp only [pairs] at hpd
      rw [Finset.mem_coe, Finset.mem_product] at hpd
      obtain ⟨hp, hd⟩ := hpd
      simp only [halfCube, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_filter] at hd
      obtain ⟨hd_box, hd_eq⟩ := hd
      simp only [Finset.mem_product, Finset.mem_range] at hd_box
      have hp_cube : pd.1 ∈ cube := by
        simp only [cube, Finset.mem_product, Finset.mem_range]
        omega
      have hq_cube : (pd.1.1 + pd.2.1, pd.1.2.1 + pd.2.2.1, pd.1.2.2 + pd.2.2.2) ∈ cube := by
        simp only [cube, Finset.mem_product, Finset.mem_range]
        omega
      have hpS : latticePt R pd.1 ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp_cube)
      have hqS : latticePt R (pd.1.1 + pd.2.1, pd.1.2.1 + pd.2.2.1, pd.1.2.2 + pd.2.2.2) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq_cube)
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mk_mem_sym2_iff.mpr ⟨hpS, hqS⟩, ?_⟩
      set q := s(latticePt R pd.1,
        latticePt R (pd.1.1 + pd.2.1, pd.1.2.1 + pd.2.2.1, pd.1.2.2 + pd.2.2.2))
      have hout : s(q.out.1, q.out.2) = q := Quot.out_eq q
      rw [Sym2.eq_iff] at hout
      rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact dist_latticePt hR pd.1 pd.2 hd_eq
      · rw [h1, h2, dist_comm]
        exact dist_latticePt hR pd.1 pd.2 hd_eq
    · intro pd₁ hpd₁ pd₂ hpd₂ heq
      rw [Finset.mem_coe] at hpd₁ hpd₂
      rw [Sym2.eq_iff] at heq
      have hsum_pos : ∀ d ∈ W, 1 ≤ d.1 + d.2.1 + d.2.2 := by
        intro d hd
        have hd_eq := (Finset.mem_filter.mp hd).2
        by_contra h0
        have h1 : d.1 = 0 := by omega
        have h2 : d.2.1 = 0 := by omega
        have h3 : d.2.2 = 0 := by omega
        rw [h1, h2, h3] at hd_eq
        omega
      have hd1_pos := hsum_pos pd₁.2 (Finset.mem_product.mp hpd₁).2
      have hd2_pos := hsum_pos pd₂.2 (Finset.mem_product.mp hpd₂).2
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := latticePt_injective hR h1
        have e2 := latticePt_injective hR h2
        have d1 : pd₁.2.1 = pd₂.2.1 := by
          have ha := congrArg Prod.fst e1
          have hb := congrArg Prod.fst e2
          dsimp only at ha hb
          omega
        have d2 : pd₁.2.2.1 = pd₂.2.2.1 := by
          have ha := congrArg (fun x => x.2.1) e1
          have hb := congrArg (fun x => x.2.1) e2
          dsimp only at ha hb
          omega
        have d3 : pd₁.2.2.2 = pd₂.2.2.2 := by
          have ha := congrArg (fun x => x.2.2) e1
          have hb := congrArg (fun x => x.2.2) e2
          dsimp only at ha hb
          omega
        exact Prod.ext e1 (Prod.ext d1 (Prod.ext d2 d3))
      · exfalso
        have e1 := latticePt_injective hR h1
        have e2 := latticePt_injective hR h2
        have s1 : pd₁.1.1 + pd₁.1.2.1 + pd₁.1.2.2 =
            (pd₂.1.1 + pd₂.2.1) + (pd₂.1.2.1 + pd₂.2.2.1) + (pd₂.1.2.2 + pd₂.2.2.2) := by
          have a := congrArg Prod.fst e1
          have b := congrArg (fun x => x.2.1) e1
          have c := congrArg (fun x => x.2.2) e1
          dsimp only at a b c
          omega
        have s2 : (pd₁.1.1 + pd₁.2.1) + (pd₁.1.2.1 + pd₁.2.2.1) + (pd₁.1.2.2 + pd₁.2.2.2) =
            pd₂.1.1 + pd₂.1.2.1 + pd₂.1.2.2 := by
          have a := congrArg Prod.fst e2
          have b := congrArg (fun x => x.2.1) e2
          have c := congrArg (fun x => x.2.2) e2
          dsimp only at a b c
          omega
        omega
  have hfn := unitDistNum_le_f 3 n S hS_card
  have hpairs_card : pairs.card = L ^ 3 * W.card := by
    simp [pairs, halfCube, pow_three, mul_assoc]
  have hnat : L ^ 3 * W.card ≤ f 3 n := by
    rw [← hpairs_card]
    exact hpairs_le.trans hfn
  have hreal : ((L : ℝ) ^ 3) * (W.card : ℝ) ≤ (f 3 n : ℝ) := by
    exact_mod_cast hnat
  calc
    ((L : ℝ) ^ 3) * ((L : ℝ) / 32 * Real.log (Nat.log 4 (L / 2) : ℝ))
        ≤ ((L : ℝ) ^ 3) * (W.card : ℝ) :=
          mul_le_mul_of_nonneg_left hW_lb (by positivity)
    _ ≤ (f 3 n : ℝ) := hreal

end

/-- Erdős showed $f_3(n) = \Omega(n^{4/3}\log\log n)$. -/
theorem erdos_1085.variants.lower_d3 :
    (fun n : ℕ ↦ (n : ℝ) ^ (4/3 : ℝ) * log (log n)) =O[atTop] (fun n ↦ (f 3 n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨30000, Filter.eventually_atTop.mpr ⟨(2000 : ℕ) ^ 3, fun n hn => ?_⟩⟩
  set k := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) with hk_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_ge : 2000 ≤ k := by
    rw [hk_def]
    refine Nat.le_floor ?_
    have h1 : ((2000 : ℝ) ^ 3) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : ((2000 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa using h1) (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hkn : k ^ 3 ≤ n := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have h3 : (k : ℝ) ^ (3 : ℝ) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hk_le (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    exact_mod_cast h3
  have hflb := f_three_lower_bound_of_cube n k (by omega) hkn
  have hn_lt_kp1 : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by
    have hlt : (n : ℝ) ^ (1 / 3 : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) ≤ ((k : ℝ) + 1) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlt.le (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    exact h3
  have hk_real : (2000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hL_ge : (k : ℝ) / 3 ≤ ((k / 2 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k / 2) + 1 := by omega
    have hcast : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hn43_le : (n : ℝ) ^ (4 / 3 : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    have h1 : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (((k : ℝ) + 1) ^ (3 : ℝ)) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa using hn_lt_kp1) (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    have h2 : ((k : ℝ) + 1) ^ 4 ≤ 2 * (k : ℝ) ^ 4 := by nlinarith
    linarith
  -- Compare log (log n) with log (Nat.log 4 ((k / 2) / 2))
  set y := Nat.log 4 ((k / 2) / 2) with hy_def
  have hy_ge : 4 ≤ y := by
    rw [hy_def]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlogn_le : Real.log (n : ℝ) ≤ 30 * (y : ℝ) := by
    have h4pow : (k / 2) / 2 < 4 ^ (y + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hk_le_4 : (k : ℝ) + 1 ≤ 5 * (4 : ℝ) ^ (y + 1) := by
      have : k + 1 ≤ 5 * 4 ^ (y + 1) := by omega
      exact_mod_cast this
    have hn_le_4 : (n : ℝ) ≤ (5 * (4 : ℝ) ^ (y + 1)) ^ 3 :=
      hn_lt_kp1.trans (pow_le_pow_left₀ (by positivity) hk_le_4 3)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((5 * (4 : ℝ) ^ (y + 1)) ^ 3) :=
      Real.log_le_log hn_pos hn_le_4
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
        have hsq : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4e
        _ = 2 := Real.log_exp 2
    have hlog5 : Real.log 5 ≤ 2 := by
      have h5e : (5 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.5 : ℝ) ≤ Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hsq : (6.25 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
        linarith
      calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h5e
        _ = 2 := Real.log_exp 2
    have hy_real : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge
    calc
      Real.log (n : ℝ) ≤ Real.log ((5 * (4 : ℝ) ^ (y + 1)) ^ 3) := hlog_le
      _ = 3 * (Real.log 5 + ((y + 1 : ℕ) : ℝ) * Real.log 4) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
      _ ≤ 3 * (2 + ((y : ℝ) + 1) * 2) := by
          push_cast; nlinarith
      _ ≤ 30 * (y : ℝ) := by linarith
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 5 * Real.log (y : ℝ) := by
    have hy_real : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (30 * (y : ℝ)) :=
      Real.log_le_log hlogn_pos hlogn_le
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog30 : Real.log 30 ≤ 4 * Real.log (y : ℝ) := by
      have h30 : (30 : ℝ) ≤ (y : ℝ) ^ 4 := by
        have hy2 : (16 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc
        Real.log 30 ≤ Real.log ((y : ℝ) ^ 4) := Real.log_le_log (by norm_num) h30
        _ = 4 * Real.log (y : ℝ) := by rw [Real.log_pow]; norm_num
    linarith
  have hlogy_pos : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := by
    refine Real.log_nonneg ?_
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by
        linarith [Real.exp_one_lt_d9]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hL4 : (k : ℝ) ^ 4 / 81 ≤ ((k / 2 : ℕ) : ℝ) ^ 4 := by
    have h1 : ((k : ℝ) / 3) ^ 4 ≤ ((k / 2 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hL_ge 4
    linarith
  have hflb' : ((k : ℝ) ^ 4 / (81 * 32)) * Real.log (y : ℝ) ≤ (f 3 n : ℝ) := by
    have h1 : (((k / 2 : ℕ) : ℝ) ^ 4 / 32) * Real.log (y : ℝ) ≤ (f 3 n : ℝ) := by
      linarith [hflb]
    have h2 : ((k : ℝ) ^ 4 / (81 * 32)) * Real.log (y : ℝ) ≤
        (((k / 2 : ℕ) : ℝ) ^ 4 / 32) * Real.log (y : ℝ) := by
      have : (k : ℝ) ^ 4 / (81 * 32) ≤ ((k / 2 : ℕ) : ℝ) ^ 4 / 32 := by linarith
      exact mul_le_mul_of_nonneg_right this hlogy_pos
    exact h2.trans h1
  have hnum : (n : ℝ) ^ (4 / 3 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      10 * (k : ℝ) ^ 4 * Real.log (y : ℝ) := by
    have := mul_le_mul hn43_le hloglog_le hloglog_nonneg (by positivity)
    linarith
  linarith

end Erdos1085
