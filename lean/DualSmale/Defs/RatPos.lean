/-
DualSmale — definitions for the explicit rational positivity lemma and comparison maps.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section

namespace DualSmale

/-- Auxiliary quadratic `A(x) = 8 - 3 x²`. -/
def ratPosA (x : ℝ) : ℝ :=
  8 - 3 * x ^ 2

/-- Tangent-disc parameter `s(x) = A(x) / 8 = 1 - 3 x² / 8`. -/
def ratPosS (x : ℝ) : ℝ :=
  ratPosA x / 8

/-- Shift parameter `t(x) = s(x) - 1/2`. -/
def ratPosLowerT (x : ℝ) : ℝ :=
  ratPosS x - 1 / 2

/-- Half-disc radius `T(x) = s(x) / x² - 1/2`. -/
def ratPosUpperT (x : ℝ) : ℝ :=
  ratPosS x / x ^ 2 - 1 / 2

/-- Marked point `w(x) = s(x) / x - 1/2`. -/
def ratPosW (x : ℝ) : ℝ :=
  ratPosS x / x - 1 / 2

/-- Pseudohyperbolic distance parameter `σ(x)`. -/
def ratPosSigma (x : ℝ) : ℝ :=
  ((ratPosW x - ratPosLowerT x) / (ratPosW x + ratPosLowerT x)) *
    ((ratPosUpperT x ^ 2 + ratPosLowerT x * ratPosW x) /
      (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x))

/-- Scaled lower-bound multiplier `H(x)`. -/
def ratPosH (x : ℝ) : ℝ :=
  (2 / (ratPosS x * x * (1 + x))) * (1 + ratPosLowerT x / (ratPosW x + 1 / 3))

/-- Rational comparison map `J(z) = z - t (t + 1/3) / (z + 1/3)`. -/
def comparisonJ (t : ℝ) (z : ℂ) : ℂ :=
  z - ((t * (t + 1 / 3) : ℝ) : ℂ) / (z + (1 / 3 : ℂ))

/-- Real restriction `J(w) = w - t (t + 1/3) / (w + 1/3)`. -/
def comparisonJReal (t w : ℝ) : ℝ :=
  w - t * (t + 1 / 3) / (w + 1 / 3)

/-- Half-disc uniformization map `U(W) = 1 / W - W / T²`. -/
def halfDiscU (T : ℝ) (W : ℂ) : ℂ :=
  1 / W - W / ((T : ℂ) ^ 2)

end DualSmale
end
end
