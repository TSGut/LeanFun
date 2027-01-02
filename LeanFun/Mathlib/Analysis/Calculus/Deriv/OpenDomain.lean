/-
Copyright (c) 2026 Timon S. Gutleb. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Timon S. Gutleb
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Sets.Opens
/-! # Derivatives on an open scalar domain

The point type carries the domain. Existence of a differentiable extension
states a local derivative without assigning function values outside that domain.
The characterisation theorem proves independence of the extension.
Reference: the ordinary local definition of differentiation; DLMF 18.8.1.
-/

@[expose] public section
open Set Filter
open scoped Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A function on an open set has derivative `d` at `x` if an extension has that derivative
there. See DLMF 1.4.4 and §1.9(ii) for the real and complex definitions. -/
def HasDerivAtOnOpen (U : TopologicalSpace.Opens 𝕜) (f : U → 𝕜)
    (d : 𝕜) (x : U) : Prop :=
  ∃ g : 𝕜 → 𝕜, (∀ y : U, g y = f y) ∧ HasDerivAt g d x

/-- Agreement on a neighbourhood of the point makes the derivative independent of the
extension. See the difference quotient in DLMF 1.4.4. -/
theorem hasDerivAtOnOpen_iff (U : TopologicalSpace.Opens 𝕜) (f : U → 𝕜)
    (d : 𝕜) (x : U) (g : 𝕜 → 𝕜) (hg : ∀ y : U, g y = f y) :
    HasDerivAtOnOpen U f d x ↔ HasDerivAt g d x := by
  constructor
  · rintro ⟨h, hh, hd⟩
    apply hd.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact (hg ⟨y, hy⟩).trans (hh ⟨y, hy⟩).symm
  · intro hd
    exact ⟨g, hg, hd⟩

/-- Uniqueness of the derivative on an open domain follows from uniqueness of the difference
quotient limit (DLMF 1.4.4). -/
theorem HasDerivAtOnOpen.unique {U : TopologicalSpace.Opens 𝕜} {f : U → 𝕜}
    {d e : 𝕜} {x : U} (hd : HasDerivAtOnOpen U f d x)
    (he : HasDerivAtOnOpen U f e x) : d = e := by
  rcases hd with ⟨g, hg, hd⟩
  exact hd.unique ((hasDerivAtOnOpen_iff U f e x g hg).mp he)

/-- Product rule on an open domain (DLMF 1.4.6). -/
theorem HasDerivAtOnOpen.mul {U : TopologicalSpace.Opens 𝕜} {f g : U → 𝕜}
    {d e : 𝕜} {x : U} (hd : HasDerivAtOnOpen U f d x)
    (he : HasDerivAtOnOpen U g e x) :
    HasDerivAtOnOpen U (fun y ↦ f y * g y) (d * g x + f x * e) x := by
  rcases hd with ⟨F, hF, hd⟩
  rcases he with ⟨G, hG, he⟩
  refine ⟨fun y ↦ F y * G y, fun y ↦ by dsimp; rw [hF y, hG y], ?_⟩
  convert hd.mul he using 1
  simp only [hF x, hG x]

/-- Differentiation of a constant multiple, the constant-factor case of DLMF 1.4.6. -/
theorem HasDerivAtOnOpen.const_mul {U : TopologicalSpace.Opens 𝕜} {f : U → 𝕜}
    {d : 𝕜} {x : U} (h : HasDerivAtOnOpen U f d x) (c : 𝕜) :
    HasDerivAtOnOpen U (fun y ↦ c * f y) (c * d) x := by
  rcases h with ⟨F, hF, hd⟩
  refine ⟨fun y ↦ c * F y, fun y ↦ by dsimp; rw [hF y], hd.const_mul c⟩

/-- A chain of successive derivatives on an open domain, starting with the original function
at order zero (DLMF 1.4.9). -/
def HasIteratedDerivOnOpen (U : TopologicalSpace.Opens 𝕜) :
    ℕ → (U → 𝕜) → (U → 𝕜) → Prop
  | 0, f, g => f = g
  | n + 1, f, g => ∃ h, HasIteratedDerivOnOpen U n f h ∧
      ∀ x, HasDerivAtOnOpen U h (g x) x

/-- A chain of length zero leaves the function unchanged, the initial case for the recursion
in DLMF 1.4.9. -/
theorem hasIteratedDerivOnOpen_zero (U : TopologicalSpace.Opens 𝕜) (f g : U → 𝕜) :
    HasIteratedDerivOnOpen U 0 f g ↔ f = g := Iff.rfl

/-- A chain of order `n + 1` differentiates the last function of an order-`n` chain at every
point of the domain (DLMF 1.4.9). -/
theorem hasIteratedDerivOnOpen_succ (U : TopologicalSpace.Opens 𝕜)
    (n : ℕ) (f g : U → 𝕜) :
    HasIteratedDerivOnOpen U (n + 1) f g ↔
      ∃ h, HasIteratedDerivOnOpen U n f h ∧ ∀ x, HasDerivAtOnOpen U h (g x) x := Iff.rfl

/-- Successive differentiation determines the final function uniquely (DLMF 1.4.4 and 1.4.9). -/
theorem HasIteratedDerivOnOpen.unique {U : TopologicalSpace.Opens 𝕜} {n : ℕ}
    {f g h : U → 𝕜} (hg : HasIteratedDerivOnOpen U n f g)
    (hh : HasIteratedDerivOnOpen U n f h) : g = h := by
  induction n generalizing f g h with
  | zero => exact hg.symm.trans hh
  | succ n ih =>
    rcases hg with ⟨g', hg', dg⟩
    rcases hh with ⟨h', hh', dh⟩
    have he := ih hg' hh'
    subst h'
    funext x
    exact (dg x).unique (dh x)
