/-
DualSmale — self-contained Palomar registry challenge statements (Theorems 1.3, 1.2 Part 1,
Theorem 1.2(b) weak-subsequence concentration, and well-definedness of D(P, a)).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace DualSmale

open Polynomial Filter Set
open scoped Topology BigOperators Classical

/-- Critical points of a complex polynomial `P`, counted with multiplicity in `P'`. -/
def criticalCopies (P : ℂ[X]) : Multiset ℂ :=
  P.derivative.roots

/-- Set of distinct critical points of `P` (zeros of `P'`). -/
def criticalPoints (P : ℂ[X]) : Set ℂ :=
  {c : ℂ | P.derivative.eval c = 0}

/-- Normalized secant slope modulus `|(P(c) - P(a)) / ((c - a) * P'(a))|`. -/
def secantRatio (P : ℂ[X]) (a c : ℂ) : ℝ :=
  ‖(P.eval c - P.eval a) / ((c - a) * P.derivative.eval a)‖

/-- Set of secant slope moduli over all critical points of `P`. -/
def secantRatios (P : ℂ[X]) (a : ℂ) : Set ℝ :=
  secantRatio P a '' criticalPoints P

/-- Dual Smale quantity `D(P, a) = max_{P'(c) = 0} |(P(c) - P(a)) / ((c - a) P'(a))|`.
    Attainment as a finite maximum is proved in `dualSmaleD_attained`. -/
def dualSmaleD (P : ℂ[X]) (a : ℂ) : ℝ :=
  sSup (secantRatios P a)

/-- Standard-normalized dual Smale quantity `D(P) = D(P, 0)`. -/
def dualSmaleD0 (P : ℂ[X]) : ℝ :=
  dualSmaleD P 0

/-- Standard normalization `deg P = d`, `P(0) = 0`, `P'(0) = 1`. -/
def IsNormalized (d : ℕ) (P : ℂ[X]) : Prop :=
  P.natDegree = d ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1

/-- Infimal dual Smale constant `D_min(d) = inf { D(P, a) : deg P = d, P'(a) ≠ 0 }`. -/
def Dmin (d : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ (P : ℂ[X]) (a : ℂ), P.natDegree = d ∧ P.derivative.eval a ≠ 0 ∧ x = dualSmaleD P a}

/-- Local inverse branch `f` of normalized `P` at `0` with maximal radius of convergence `ρ > 0`. -/
def IsFirstInverseBranch (P : ℂ[X]) (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  0 < ρ ∧
  DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧
  f 0 = 0 ∧
  (∀ w ∈ Metric.ball 0 ρ, P.eval (f w) = w) ∧
  (∀ (r : ℝ) (g : ℂ → ℂ), ρ < r →
    DifferentiableOn ℂ g (Metric.ball 0 r) →
    g 0 = 0 →
    (∀ w ∈ Metric.ball 0 r, P.eval (g w) = w) → False)

/-- First singular target `v` on `{|w| = ρ}` with critical radial endpoint `c₁`. -/
def IsFirstSingularTarget (P : ℂ[X]) (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ) : Prop :=
  ‖v‖ = ρ ∧
  P.derivative.eval c₁ = 0 ∧
  P.eval c₁ = v ∧
  Tendsto (fun t : ℝ => f ((t : ℂ) * v)) (𝓝[<] 1) (𝓝 c₁)

namespace Paper

/-- Well-definedness and maximum attainment of `D(P, a)` for `deg P ≥ 2` and `P'(a) ≠ 0`. -/
theorem dualSmaleD_attained (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    (criticalPoints P).Finite ∧
    (criticalPoints P).Nonempty ∧
    (∀ c ∈ criticalPoints P, c ≠ a) ∧
    (∃ c ∈ criticalPoints P, dualSmaleD P a = secantRatio P a c) ∧
    (∀ c ∈ criticalPoints P, secantRatio P a c ≤ dualSmaleD P a) := by
  sorry

/-- Theorem 1.3 (`thm:linear`): Unconditional all-degree linear bound `D(P, a) > 2 / (5 d)`
    for every `d ≥ 2`, every complex polynomial `P` of degree `d`, and every `a` with `P'(a) ≠ 0`. -/
theorem thm_1_3_linear_bound (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    2 / (5 * (d : ℝ)) < dualSmaleD P a := by
  sorry

/-- Theorem 1.2 (`thm:asymp`), Part 1: Sharp asymptotic constant `lim_{d → ∞} d * D_min(d) = 1`. -/
theorem thm_1_2_asymptotic_constant :
    Tendsto (fun d : ℕ => (d : ℝ) * Dmin d) atTop (𝓝 1) := by
  sorry

/-- Theorem 1.2 (`thm:asymp`), Part 2(b) weak-convergence subsequence rigidity:
    along any strictly increasing subsequence `d_k` on which `A_{d_k} → A ∈ 𝕋` and the empirical
    joint law of `(c / d_k, P_{d_k}(c))` converges weakly to a linear functional `μ` (on continuous
    bounded functions), `μ` is the point mass `δ_{(u₀, A)}` for some `u₀ ∈ 𝕋`. -/
theorem thm_1_2_rigidity_weak_subsequence
    (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A c₁ : ℕ → ℂ) (subseq : ℕ → ℕ) (Alim : ℂ)
    (hsub : StrictMono subseq)
    (hnorm : ∀ d, 2 ≤ d → IsNormalized d (P d))
    (hinv : ∀ d, 2 ≤ d → IsFirstInverseBranch (P d) (f d) 1)
    (hsing : ∀ d, 2 ≤ d → IsFirstSingularTarget (P d) (f d) 1 (A d) (c₁ d))
    (hlim : Tendsto (fun d : ℕ => (d : ℝ) * dualSmaleD0 (P d)) atTop (𝓝 1))
    (hAlim : Tendsto (fun k => A (subseq k)) atTop (𝓝 Alim))
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k =>
        let d := subseq k
        (((d - 1 : ℕ) : ℝ)⁻¹) *
          ((criticalCopies (P d)).map (fun c => φ (c / (d : ℂ), (P d).eval c))).sum)
        atTop (𝓝 (μ φ))) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
        μ φ = φ (u₀, Alim) := by
  sorry

end Paper
end DualSmale
end
end
