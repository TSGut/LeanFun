/-
Copyright (c) 2026 Timon S. Gutleb. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Timon S. Gutleb
-/
module
public import LeanFun.Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric.Domain
public import LeanFun.Mathlib.Analysis.SpecialFunctions.Gamma.Domain
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-! # Classical regularized hypergeometric series
Coefficients use the entire reciprocal Gamma function. Values exist exactly on
the natural-order convergence domain. See DLMF 15.2.2 and 16.2.5.
-/
@[expose] public noncomputable section
open Polynomial Filter
open scoped Topology
namespace Complex

/-- The regularized hypergeometric coefficients of DLMF 16.2.5, using reciprocal Gamma also at
its zeros (DLMF §5.2(i)). -/
def regularizedHGFunCoeffOn (a b : Multiset ℂ) (n : ℕ) : ℂ :=
  (a.map (ascPochhammer ℂ n).eval).prod *
    (b.map (fun c ↦ reciprocalGamma (c + n))).prod / (n.factorial : ℂ)


/-- The regularized Gauss coefficients in terms of reciprocal Gamma (DLMF 15.2.2). -/
theorem regularizedHGFunCoeffOn_gauss (a b c : ℂ) (n : ℕ) :
    regularizedHGFunCoeffOn {a, b} {c} n =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        reciprocalGamma (c + n) / (n.factorial : ℂ) := by
  simp [regularizedHGFunCoeffOn]

/-- Points where the regularized series of DLMF 16.2.5 converges in increasing index order. -/
abbrev RegularizedHGSeriesPoint (a b : Multiset ℂ) :=
  {z : ℂ // ∃ s : ℂ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
    regularizedHGFunCoeffOn a b n * z ^ n) atTop (𝓝 s)}

/-- The sum of the regularized hypergeometric series on its convergence domain (DLMF 16.2.5). -/
def regularizedHGFunOn (a b : Multiset ℂ) (z : RegularizedHGSeriesPoint a b) : ℂ :=
  z.property.choose

/-- The ordered partial sums of DLMF 16.2.5 converge to the regularized value. -/
theorem tendsto_regularizedHGFunOn (a b : Multiset ℂ)
    (z : RegularizedHGSeriesPoint a b) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      regularizedHGFunCoeffOn a b n * z.val ^ n) atTop (𝓝 (regularizedHGFunOn a b z)) :=
  z.property.choose_spec

/-- Any limit of the ordered partial sums of DLMF 16.2.5 equals the regularized value. -/
theorem regularizedHGFunOn_eq_of_tendsto (a b : Multiset ℂ)
    (z : RegularizedHGSeriesPoint a b) {s : ℂ}
    (hs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      regularizedHGFunCoeffOn a b n * z.val ^ n) atTop (𝓝 s)) :
    regularizedHGFunOn a b z = s :=
  tendsto_nhds_unique (tendsto_regularizedHGFunOn a b z) hs

/-- Unconditional convergence of the regularized series (DLMF 16.2.5) gives a point
in its domain. -/
def RegularizedHGSeriesPoint.ofHasSum (a b : Multiset ℂ) {z s : ℂ}
    (hs : HasSum (fun n ↦ regularizedHGFunCoeffOn a b n * z ^ n) s) :
    RegularizedHGSeriesPoint a b := ⟨z, s, hs.tendsto_sum_nat⟩

/-- An unconditional sum of the regularized series (DLMF 16.2.5) equals its ordered sum. -/
theorem regularizedHGFunOn_ofHasSum (a b : Multiset ℂ) {z s : ℂ}
    (hs : HasSum (fun n ↦ regularizedHGFunCoeffOn a b n * z ^ n) s) :
    regularizedHGFunOn a b (.ofHasSum a b hs) = s :=
  regularizedHGFunOn_eq_of_tendsto a b _ hs.tendsto_sum_nat

/-- The regularized Gauss series (DLMF 15.2.2) as a special case of DLMF 16.2.5. -/
abbrev regularizedGaussHGFunOn (a b c : ℂ)
    (z : RegularizedHGSeriesPoint {a, b} {c}) : ℂ := regularizedHGFunOn {a, b} {c} z

end Complex

namespace Complex
/-- For `c` away from the poles of Gamma, dividing the ordinary Gauss coefficient by Gamma at
`c` gives the regularized coefficient (DLMF 15.2.1–15.2.2 and 5.2.5). -/
theorem regularizedHGFunCoeffOn_eq_gauss_div_Gamma (a b : ℂ) (c : GammaPoint) (n : ℕ) :
    regularizedHGFunCoeffOn {a, b} {c.val} n =
      ordinaryHypergeometricCoefficientOn (.ofNoPole a b c.val c.property) n / GammaOn c := by
  classical
  have hcn : (ascPochhammer ℂ n).eval c.val ≠ 0 := by
    intro hz
    obtain ⟨k,_,hk⟩ := (ascPochhammer_eval_eq_zero_iff _ _).mp hz
    exact c.property k (by simpa using congrArg Neg.neg hk.symm)
  have hr : reciprocalGamma (c.val+n) = (GammaOn (c.addNat n))⁻¹ := by
    change reciprocalGamma (c.addNat n).val = _
    rw [reciprocalGamma, dite_eq_left (c.addNat n).property]
  rw [regularizedHGFunCoeffOn_gauss, hr,
    ordinaryHypergeometricCoefficientOn_eq_div _ n hcn]
  dsimp only [GaussParameters.ofNoPole]
  rw [← GammaOn_add_nat_div c n]
  have h0 := GammaOn_ne_zero c
  have hn := GammaOn_ne_zero (c.addNat n)
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

/-- For `c` away from the poles of Gamma, convergence of the ordinary Gauss series implies
convergence of the regularized series (DLMF 15.2.1–15.2.2). -/
def RegularizedHGSeriesPoint.ofGauss (a b : ℂ) (c : GammaPoint)
    (z : GaussSeriesPoint (GaussParameters.ofNoPole a b c.val c.property)) :
    RegularizedHGSeriesPoint {a, b} {c.val} := by
  refine ⟨z.val, ordinaryHypergeometricOn _ z / GammaOn c, ?_⟩
  have h := (tendsto_ordinaryHypergeometricOn _ z).div_const (GammaOn c)
  simpa only [regularizedHGFunCoeffOn_eq_gauss_div_Gamma,
    div_mul_eq_mul_div, Finset.sum_div] using h

/-- Dividing the ordinary Gauss sum by Gamma at a non-pole `c` gives the regularized sum,
including at points of conditional convergence (DLMF 15.2.1–15.2.2 and 16.2.5). -/
theorem ordinaryHypergeometricOn_div_Gamma_eq (a b : ℂ) (c : GammaPoint)
    (z : GaussSeriesPoint (GaussParameters.ofNoPole a b c.val c.property)) :
    ordinaryHypergeometricOn _ z / GammaOn c =
      regularizedGaussHGFunOn a b c.val (.ofGauss a b c z) := by
  symm
  apply regularizedHGFunOn_eq_of_tendsto
  have h := (tendsto_ordinaryHypergeometricOn _ z).div_const (GammaOn c)
  simpa only [RegularizedHGSeriesPoint.ofGauss,
    regularizedHGFunCoeffOn_eq_gauss_div_Gamma, div_mul_eq_mul_div, Finset.sum_div] using h
end Complex
