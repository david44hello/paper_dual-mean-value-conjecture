/-
DualSmale — core definitions for the dual Smale mean value conjecture.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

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

/-- Finite set of distinct critical points of `P` (for `P' ≠ 0`, equals `criticalPoints P`). -/
def criticalPointFinset (P : ℂ[X]) : Finset ℂ :=
  P.derivative.roots.toFinset

/-- Normalized secant slope modulus `|(P(c) - P(a)) / ((c - a) * P'(a))|`. -/
def secantRatio (P : ℂ[X]) (a c : ℂ) : ℝ :=
  ‖(P.eval c - P.eval a) / ((c - a) * P.derivative.eval a)‖

/-- Set of secant slope moduli over all critical points of `P`. -/
def secantRatios (P : ℂ[X]) (a : ℂ) : Set ℝ :=
  secantRatio P a '' criticalPoints P

/-- Dual Smale quantity `D(P, a) = max_{P'(c) = 0} |(P(c) - P(a)) / ((c - a) P'(a))|`.
    Attainment as a finite maximum is proved separately for `deg P ≥ 2` and `P'(a) ≠ 0`. -/
def dualSmaleD (P : ℂ[X]) (a : ℂ) : ℝ :=
  sSup (secantRatios P a)

/-- Standard-normalized dual Smale quantity `D(P) = D(P, 0)`. -/
def dualSmaleD0 (P : ℂ[X]) : ℝ :=
  dualSmaleD P 0

/-- Standard normalization `deg P = d`, `P(0) = 0`, `P'(0) = 1`. -/
def IsNormalized (d : ℕ) (P : ℂ[X]) : Prop :=
  P.natDegree = d ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1

/-- Affine normalization `Q(z) = (P(a + z) - P(a)) / P'(a)`. -/
def normalizePoly (P : ℂ[X]) (a : ℂ) : ℂ[X] :=
  C (P.derivative.eval a)⁻¹ * (P.comp (X + C a) - C (P.eval a))

/-- Radial rescaling `P(z) ↦ ρ⁻¹ P(ρ z)` (first inverse units). -/
def rescalePoly (P : ℂ[X]) (ρ : ℝ) : ℂ[X] :=
  C ((ρ : ℂ)⁻¹) * P.comp (C (ρ : ℂ) * X)

/-- Extremal shifted-power polynomial `((1 + z)^d - 1) / d`. -/
def shiftedPower (d : ℕ) : ℂ[X] :=
  C ((d : ℂ)⁻¹) * ((X + 1) ^ d - 1)

/-- Coincident-critical-point extremal form `P(z) = A (z - c)^d + B` with `A ≠ 0`. -/
def IsExtremalForm (d : ℕ) (P : ℂ[X]) : Prop :=
  ∃ (A B c : ℂ), A ≠ 0 ∧ P = C A * (X - C c) ^ d + C B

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

/-- Positive logarithm `log⁺ x = max 0 (log x)`. -/
def logPos (x : ℝ) : ℝ :=
  max 0 (Real.log x)

/-- Negative logarithm `log⁻ x = max 0 (-log x)`. -/
def logNeg (x : ℝ) : ℝ :=
  max 0 (-Real.log x)

/-- Farthest critical radius `R = max_j |c_j|`. -/
def maxCritRadius (P : ℂ[X]) : ℝ :=
  sSup ((fun c : ℂ => ‖c‖) '' criticalPoints P)

/-- Nearest critical radius `r = min_j |c_j|`. -/
def minCritRadius (P : ℂ[X]) : ℝ :=
  sInf ((fun c : ℂ => ‖c‖) '' criticalPoints P)

/-- Maximum critical value modulus `M = max_j |P(c_j)|`. -/
def maxCritValue (P : ℂ[X]) : ℝ :=
  sSup ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P)

/-- Reciprocal geometric mean of critical distances `G = (∏ |c_j|⁻¹)^(1/n)`. -/
def critGeomMean (P : ℂ[X]) : ℝ :=
  (((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod) ^ (1 / ((P.natDegree - 1 : ℕ) : ℝ))

/-- Empirical centroid of `c / d` over the `d - 1` critical copies. -/
def empiricalCentroid (P : ℂ[X]) : ℂ :=
  (((P.natDegree - 1 : ℕ) : ℂ)⁻¹) *
    ((criticalCopies P).map (fun c : ℂ => c / (P.natDegree : ℂ))).sum

/-- Empirical variance of `c / d` over the `d - 1` critical copies. -/
def empiricalVariance (P : ℂ[X]) : ℝ :=
  (((P.natDegree - 1 : ℕ) : ℝ)⁻¹) *
    ((criticalCopies P).map (fun c : ℂ => ‖c / (P.natDegree : ℂ) - empiricalCentroid P‖ ^ 2)).sum

/-- Open tangent disc `Δ_s = { w : |w - s v| < s |v| }`. -/
def tangentDisc (v : ℂ) (s : ℝ) : Set ℂ :=
  {w : ℂ | ‖w - (s : ℂ) * v‖ < s * ‖v‖}

/-- Localized target-disc component `V_δ` of `{|P - v| < δ |v|}` containing `c₁`. -/
def localMassDomain (P : ℂ[X]) (v c₁ : ℂ) (δ : ℝ) : Set ℂ :=
  connectedComponentIn {z : ℂ | ‖P.eval z - v‖ < δ * ‖v‖} c₁

/-- Layer component `C_h` containing `c₁` of `{|P - s_h v| < s_h |v|, |P| > h |v|}` with `s_h = 1 - 3h/8`. -/
def layerDomain (P : ℂ[X]) (v c₁ : ℂ) (h : ℝ) : Set ℂ :=
  let s : ℝ := 1 - 3 * h / 8
  connectedComponentIn {z : ℂ | ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ ∧ h * ‖v‖ < ‖P.eval z‖} c₁

/-- Cumulative reciprocal-square mass `M(h) = d ∑_{c ∈ C_h} ρ² / |c|²` (counted with multiplicity). -/
def layerMassM (P : ℂ[X]) (v c₁ : ℂ) (h : ℝ) : ℝ :=
  (P.natDegree : ℝ) *
    (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
      (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum

/-- Weighted secant-square sum `d ∑_{c ∈ C_h} |P(c) / c|²` (counted with multiplicity). -/
def layerSecantSum (P : ℂ[X]) (v c₁ : ℂ) (h : ℝ) : ℝ :=
  (P.natDegree : ℝ) *
    (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
      (fun c : ℂ => ‖P.eval c / c‖ ^ 2)).sum

/-- Weighted secant-square sum over `V_δ` (counted with multiplicity). -/
def localMassSum (P : ℂ[X]) (v c₁ : ℂ) (δ : ℝ) : ℝ :=
  (((criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ)).map
    (fun c : ℂ => ‖P.eval c / c‖ ^ 2)).sum

end DualSmale
end
end
