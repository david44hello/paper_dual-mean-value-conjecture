/-
DualSmale — named classical complex-analysis background hypotheses (not project axioms).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Defs.RatPos

@[expose] public section

noncomputable section

namespace DualSmale.Background

open DualSmale Polynomial Set Filter
open scoped Topology BigOperators Classical

/-- NAMED HYPOTHESIS, NOT AN AXIOM.
Classical planar potential theory and conformal uniformization for Section 2
(existence of the maximal local inverse branch and a first singular target, mixed Grunsky
Dirichlet-area estimate, Green normal-derivative limit via Schwarz reflection, sharp finite
Blaschke critical-product bound, Riemann mapping of simply connected preimage components,
and Julia's lemma / Schwarz–Pick on the right half-plane).
Provides (1) existence of a first inverse branch `(f, ρ)` and first singular target `(v, c₁)`
for every normalized polynomial `P` of degree `d ≥ 2`, and (2) for every such `(f, ρ, v, c₁)`,
positive half-plane heights `x` and Blaschke-product radii `u` on `V_δ` (`δ ∈ (0, 1)`) and on
`C_h` (`h ∈ (0, 1)`) obeying Corollary 2.2, Schwarz–Pick, Julia's lower bound on `X`, and
Lemma 2.3's critical-product inequality.
All algebraic height-sum deductions, Lemma 2.5 rational positivity, comparison-map identities,
nestedness of `C_h`, layer-cake integration, `1 / (25 d)`, and `D(P, a) > 2 / (5 d)` are proved
unconditionally in Lean from this hypothesis. -/
def Section2ConformalHeightFact : Prop :=
  (∀ (d : ℕ), 2 ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
    ∃ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
      IsFirstInverseBranch P f ρ ∧
      IsFirstSingularTarget P f ρ v c₁) ∧
  (∀ (d : ℕ), 2 ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
    ∀ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
      IsFirstInverseBranch P f ρ →
      IsFirstSingularTarget P f ρ v c₁ →
      (∀ (δ : ℝ), 0 < δ → δ < 1 →
        let s : ℝ := (1 + δ) / 2
        ∃ (m : ℕ) (pts : Fin m → ℂ) (X : ℝ) (u : Fin m → ℝ) (x : ℂ → ℝ),
          ((List.ofFn pts : List ℂ) : Multiset ℂ) =
            (criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ) ∧
          0 < X ∧ s * δ / (4 - δ) ≤ X ∧
          (∀ c ∈ localMassDomain P v c₁ δ, 0 < x c) ∧ (∀ j, 0 ≤ u j) ∧
          (∀ j, |X - x (pts j)| / (X + x (pts j)) ≤ u j) ∧
          (∏ j, u j) ≤ Real.sqrt (1 / 4) ∧
          (∀ c ∈ criticalCopies P, c ∈ localMassDomain P v c₁ δ →
            (2 * x c / (d : ℝ)) * (‖P.eval c‖ / (s * ‖v‖)) ^ 2 ≤
              ‖P.eval c / c‖ ^ 2)) ∧
      (∀ (h : ℝ), 0 < h → h < 1 →
        let r : ℝ := Real.sqrt h
        let s : ℝ := ratPosS r
        let t : ℝ := ratPosLowerT r
        let w : ℝ := ratPosW r
        let σ : ℝ := ratPosSigma r
        ∃ (m : ℕ) (pts : Fin m → ℂ) (X : ℝ) (u : Fin m → ℝ) (x : ℂ → ℝ),
          ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
            (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) ∧
          0 < X ∧ comparisonJReal t w ≤ X ∧
          (∀ j, 0 < x (pts j)) ∧ (∀ j, 0 ≤ u j) ∧
          (∀ j, |X - x (pts j)| / (X + x (pts j)) ≤ u j) ∧
          (∏ j, u j) ≤ Real.sqrt σ ∧
          (∀ j, 2 * x (pts j) / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖pts j‖ ^ 2)))

end DualSmale.Background
end
end
