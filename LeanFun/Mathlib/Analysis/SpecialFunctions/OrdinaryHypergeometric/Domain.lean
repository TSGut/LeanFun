/-
Copyright (c) 2026 Timon S. Gutleb. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Timon S. Gutleb
-/
module
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Classical Gauss-series inputs
Every nonzero numerator coefficient has a nonzero denominator. Termination
is taken before a later denominator pole, with the finite-polynomial meaning
of DLMF 15.2.4--15.2.5 (including coincident terminating parameters). This is
not diagonal parameter cancellation (DLMF 15.2.6). Values use natural-order
convergence and hence include conditional convergence on the unit circle.
-/
@[expose] public noncomputable section
open Polynomial Filter
open scoped Topology
section Coefficients
variable {K : Type*} [Field K] [CharZero K]

/-- Gauss parameters for which a zero denominator forces a zero numerator at the same index
(DLMF 15.2.1, with the terminating convention of 15.2.4–15.2.5). -/
structure GaussParameters (K : Type*) [Field K] [CharZero K] where
  a : K
  b : K
  c : K
  denominator : ∀ n : ℕ, (ascPochhammer K n).eval c = 0 →
    (ascPochhammer K n).eval a * (ascPochhammer K n).eval b = 0

/-- The Gauss coefficient of DLMF 15.2.1. A vanishing numerator gives zero even when the
denominator also vanishes, as in the polynomial convention of DLMF 15.2.4–15.2.5. -/
def ordinaryHypergeometricCoefficientOn (p : GaussParameters K) (n : ℕ) : K := by
  classical
  exact if (ascPochhammer K n).eval p.a * (ascPochhammer K n).eval p.b = 0 then 0 else
    ((ascPochhammer K n).eval p.a * (ascPochhammer K n).eval p.b) /
      ((ascPochhammer K n).eval p.c * (n.factorial : K))

/-- A nonzero numerator in the Gauss series of DLMF 15.2.1 has a nonzero denominator. -/
theorem GaussParameters.denominator_ne_zero (p : GaussParameters K) (n : ℕ)
    (h : (ascPochhammer K n).eval p.a * (ascPochhammer K n).eval p.b ≠ 0) :
    (ascPochhammer K n).eval p.c * (n.factorial : K) ≠ 0 := by
  exact mul_ne_zero (fun hc ↦ h (p.denominator n hc)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- A vanishing numerator gives a zero coefficient, including simultaneous termination
(DLMF 15.2.4–15.2.5). -/
theorem ordinaryHypergeometricCoefficientOn_eq_zero (p : GaussParameters K) (n : ℕ)
    (h : (ascPochhammer K n).eval p.a * (ascPochhammer K n).eval p.b = 0) :
    ordinaryHypergeometricCoefficientOn p n = 0 := by
  simp only [ordinaryHypergeometricCoefficientOn, h, ite_true]

/-- When the denominator is nonzero, the Gauss coefficient is the quotient in DLMF 15.2.1. -/
theorem ordinaryHypergeometricCoefficientOn_eq_div (p : GaussParameters K) (n : ℕ)
    (_h : (ascPochhammer K n).eval p.c ≠ 0) :
    ordinaryHypergeometricCoefficientOn p n =
      ((ascPochhammer K n).eval p.a * (ascPochhammer K n).eval p.b) /
        ((ascPochhammer K n).eval p.c * (n.factorial : K)) := by
  classical
  unfold ordinaryHypergeometricCoefficientOn
  split_ifs with h
  · rw [h, zero_div]
  · rfl


/-- A denominator parameter outside the nonpositive integers is admissible (DLMF 15.2.1). -/
def GaussParameters.ofNoPole (a b c : K) (hc : ∀ k : ℕ, c ≠ -(k : K)) :
    GaussParameters K := ⟨a, b, c, fun n hn ↦ by
  obtain ⟨k, _, hk⟩ := (ascPochhammer_eval_eq_zero_iff n c).mp hn
  exact False.elim (hc k ((neg_neg c).symm.trans (congrArg Neg.neg hk.symm)))⟩

/-- For `b = -k`, nonzero denominators through degree `k` suffice (DLMF 15.2.4–15.2.5). -/
def GaussParameters.ofTerminatingRight (a c : K) (k : ℕ)
    (hc : ∀ n ≤ k, (ascPochhammer K n).eval c ≠ 0) : GaussParameters K :=
  ⟨a, -(k : K), c, fun n hn ↦ by
    by_cases h : n ≤ k
    · exact False.elim (hc n h hn)
    · have hz : (ascPochhammer K n).eval (-(k : K)) = 0 :=
        (ascPochhammer_eval_eq_zero_iff n (-(k : K))).mpr ⟨k, by omega, by simp⟩
      rw [hz, mul_zero]⟩

/-- Exchanging the numerator parameters preserves admissibility by symmetry in DLMF 15.2.1. -/
def GaussParameters.swap (p : GaussParameters K) : GaussParameters K :=
  ⟨p.b, p.a, p.c, fun n hn ↦ by simpa only [mul_comm] using p.denominator n hn⟩

/-- For `a = -k`, nonzero denominators through degree `k` suffice (DLMF 15.2.4–15.2.5). -/
def GaussParameters.ofTerminatingLeft (b c : K) (k : ℕ)
    (hc : ∀ n ≤ k, (ascPochhammer K n).eval c ≠ 0) : GaussParameters K :=
  (GaussParameters.ofTerminatingRight b c k hc).swap

end Coefficients

section Values
variable {K : Type*} [RCLike K]

/-- Points where the Gauss series of DLMF 15.2.1 converges in increasing index order. -/
abbrev GaussSeriesPoint (p : GaussParameters K) :=
  {z : K // ∃ s : K, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
    ordinaryHypergeometricCoefficientOn p n * z ^ n) atTop (𝓝 s)}

/-- The sum of the Gauss series on its convergence domain (DLMF 15.2.1 and 15.2.4–15.2.5). -/
def ordinaryHypergeometricOn (p : GaussParameters K) (z : GaussSeriesPoint p) : K :=
  z.property.choose

/-- The partial sums of the Gauss series (DLMF 15.2.1) converge to its value in index order. -/
theorem tendsto_ordinaryHypergeometricOn (p : GaussParameters K) (z : GaussSeriesPoint p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ordinaryHypergeometricCoefficientOn p n * z.val ^ n) atTop
      (𝓝 (ordinaryHypergeometricOn p z)) := z.property.choose_spec

/-- Any limit of the ordered partial sums of DLMF 15.2.1 equals the Gauss series value. -/
theorem ordinaryHypergeometricOn_eq_of_tendsto (p : GaussParameters K) (z : GaussSeriesPoint p)
    {s : K} (hs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ordinaryHypergeometricCoefficientOn p n * z.val ^ n) atTop (𝓝 s)) :
    ordinaryHypergeometricOn p z = s :=
  tendsto_nhds_unique (tendsto_ordinaryHypergeometricOn p z) hs

/-- Unconditional convergence of the Gauss series (DLMF 15.2.1) gives a point in its domain. -/
def GaussSeriesPoint.ofHasSum (p : GaussParameters K) {z s : K}
    (hs : HasSum (fun n ↦ ordinaryHypergeometricCoefficientOn p n * z ^ n) s) :
    GaussSeriesPoint p := ⟨z, s, hs.tendsto_sum_nat⟩

/-- An unconditional sum of the Gauss series (DLMF 15.2.1) equals its ordered sum. -/
theorem ordinaryHypergeometricOn_ofHasSum (p : GaussParameters K) {z s : K}
    (hs : HasSum (fun n ↦ ordinaryHypergeometricCoefficientOn p n * z ^ n) s) :
    ordinaryHypergeometricOn p (.ofHasSum p hs) = s :=
  ordinaryHypergeometricOn_eq_of_tendsto p _ hs.tendsto_sum_nat

/-- If either numerator parameter is `-k`, all coefficients beyond degree `k` vanish
(DLMF 15.2.4–15.2.5). -/
theorem ordinaryHypergeometricCoefficientOn_eq_zero_of_termination
    (p : GaussParameters K) {k n : ℕ} (hk : p.a = -(k : K) ∨ p.b = -(k : K))
    (hn : k < n) : ordinaryHypergeometricCoefficientOn p n = 0 := by
  apply ordinaryHypergeometricCoefficientOn_eq_zero
  have h : (ascPochhammer K n).eval (-(k : K)) = 0 :=
    (ascPochhammer_eval_eq_zero_iff n (-(k : K))).mpr ⟨k, hn, by simp⟩
  rcases hk with hk | hk
  · rw [hk, h, zero_mul]
  · rw [hk, h, mul_zero]

/-- A terminating Gauss series converges at every argument (DLMF 15.2.4–15.2.5). -/
def GaussSeriesPoint.ofTerminating (p : GaussParameters K) (k : ℕ)
    (hk : p.a = -(k : K) ∨ p.b = -(k : K)) (z : K) : GaussSeriesPoint p :=
  .ofHasSum p (z := z) (hasSum_sum_of_ne_finset_zero (s := Finset.range (k + 1)) (fun n hn ↦ by
    rw [ordinaryHypergeometricCoefficientOn_eq_zero_of_termination p hk
      (by simpa using hn), zero_mul]))

/-- A terminating Gauss series equals its finite polynomial sum (DLMF 15.2.4–15.2.5). -/
theorem ordinaryHypergeometricOn_terminating (p : GaussParameters K) (k : ℕ)
    (hk : p.a = -(k : K) ∨ p.b = -(k : K)) (z : K) :
    ordinaryHypergeometricOn p (.ofTerminating p k hk z) =
      ∑ n ∈ Finset.range (k + 1), ordinaryHypergeometricCoefficientOn p n * z ^ n :=
  ordinaryHypergeometricOn_ofHasSum p _

end Values

section ShiftParameters
variable {K : Type*} [Field K] [CharZero K]
/-- For nonconstant admissible data, the linear coefficient in DLMF 15.2.1 requires `c ≠ 0`. -/
theorem GaussParameters.c_ne_zero (p : GaussParameters K) (h : p.a * p.b ≠ 0) :
    p.c ≠ 0 := by
  intro hc
  have hz := p.denominator 1 (by simpa using hc)
  simp only [ascPochhammer_one, eval_X] at hz
  exact h hz

/-- The parameter shift in DLMF 15.5.1 preserves admissibility for a nonconstant Gauss series. -/
def GaussParameters.shift (p : GaussParameters K) (h : p.a * p.b ≠ 0) :
    GaussParameters K := ⟨p.a + 1, p.b + 1, p.c + 1, fun n hn ↦ by
  have hc : (ascPochhammer K (n + 1)).eval p.c = 0 := by
    simp only [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_one]
    rw [hn, mul_zero]
  have hz := p.denominator (n + 1) hc
  simp only [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_one] at hz
  apply (mul_eq_zero.mp (show (p.a * p.b) *
    ((ascPochhammer K n).eval (p.a + 1) * (ascPochhammer K n).eval (p.b + 1)) = 0 by
    convert hz using 1; ring)).resolve_left h⟩

/-- If either numerator parameter is zero, all positive-degree coefficients vanish
(DLMF 15.2.4–15.2.5). -/
theorem ordinaryHypergeometricCoefficientOn_succ_of_constant (p : GaussParameters K)
    (h : p.a * p.b = 0) (n : ℕ) :
    ordinaryHypergeometricCoefficientOn p (n + 1) = 0 := by
  apply ordinaryHypergeometricCoefficientOn_eq_zero
  simp only [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_one]
  calc
    _ = (p.a * p.b) * ((ascPochhammer K n).eval (p.a + 1) *
      (ascPochhammer K n).eval (p.b + 1)) := by ring
    _ = 0 := by rw [h, zero_mul]

/-- The coefficient identity for the first derivative of a nonconstant Gauss series (DLMF 15.2.1
and 15.5.1). -/
theorem ordinaryHypergeometricCoefficientOn_shift (p : GaussParameters K)
    (h : p.a * p.b ≠ 0) (n : ℕ) :
    ((n : K) + 1) * ordinaryHypergeometricCoefficientOn p (n + 1) =
      (p.a * p.b / p.c) * ordinaryHypergeometricCoefficientOn (p.shift h) n := by
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnum : (ascPochhammer K (n + 1)).eval p.a * (ascPochhammer K (n + 1)).eval p.b =
      (p.a * p.b) * ((ascPochhammer K n).eval (p.shift h).a *
        (ascPochhammer K n).eval (p.shift h).b) := by
    simp only [GaussParameters.shift, ascPochhammer_succ_left, eval_mul,
      eval_X, eval_comp, eval_add, eval_one]
    ring
  by_cases hz : (ascPochhammer K n).eval (p.shift h).a *
      (ascPochhammer K n).eval (p.shift h).b = 0
  · rw [ordinaryHypergeometricCoefficientOn_eq_zero (p.shift h) n hz,
      ordinaryHypergeometricCoefficientOn_eq_zero p (n + 1) (by rw [hnum, hz, mul_zero])]
    simp only [mul_zero]
  · have hc : (ascPochhammer K n).eval (p.shift h).c ≠ 0 :=
      fun he ↦ hz ((p.shift h).denominator n he)
    have hc0 := p.c_ne_zero h
    have hcn : (ascPochhammer K (n + 1)).eval p.c ≠ 0 := by
      simpa only [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp,
        eval_add, eval_one, GaussParameters.shift] using mul_ne_zero hc0 hc
    rw [ordinaryHypergeometricCoefficientOn_eq_div p (n + 1) hcn,
      ordinaryHypergeometricCoefficientOn_eq_div (p.shift h) n hc, hnum]
    simp only [GaussParameters.shift, ascPochhammer_succ_left, eval_mul, eval_X,
      eval_comp, eval_add, eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one] at hc ⊢
    field_simp

end ShiftParameters
