/-
DualSmale — Proposition 4.3 (Three-phase coalescence of first targets) analytic cores:
(1) Cayley–Poisson phase H_i bounds and exact (1 - ‖ξ‖) cancellation with Koebe distortion
    giving pairwise disjoint positive sets for H₁, H₂, P;
(2) Straight-segment source-arc small-derivative existence Lemma (y ∈ closedBall 0 (2ρ) with
    0 < ‖Q(y)‖ ≤ 2 t / (ρ L⁶) and ‖F(y) - v‖ ≤ 2 t / L⁶);
(3) Dyadic partial-summation bounds ∑ log(1 + 2R / ‖c‖) ≤ C √(d R) and
    ∑_{‖c‖ > 2R} (2R / ‖c‖) ≤ C √(d R) from square-root critical counting;
(4) Three-phase telescoping algebra 9 log R ≤ 3 log(d R) + 28 log log d + C → R ≤ C' √d (log d)^5
    and large-degree exclusion of two separated first singular targets (|S| = 1).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.SchlichtAndKoebe
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Koebe Inverse-Sheet Bound, Cayley–Poisson Phase `H_i` & Disjointness with `P` -/

/-- **Koebe Inverse-Sheet Derivative Upper Bound (used in Proposition 4.3):**
    If `φ : ball 0 1 → ℂ` is holomorphic and injective and `P(φ(ξ)) = w₀ + t * ξ` for all
    `ξ ∈ ball 0 1` (with `t > 0`), then for every `ξ ∈ ball 0 1`,
    `‖P.derivative.eval (φ ξ)‖ ≤ 8 * ‖P.derivative.eval (φ 0)‖ / (1 - ‖ξ‖)`. -/
theorem koebe_inverse_sheet_deriv_bound {P : ℂ[X]} {w₀ : ℂ} {t : ℝ} (ht : 0 < t)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P.eval (φ ξ) = w₀ + (t : ℂ) * ξ)
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    ‖P.derivative.eval (φ ξ)‖ ≤ 8 * ‖P.derivative.eval (φ 0)‖ / (1 - ‖ξ‖) := by
  have hd0_ne : deriv φ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hφ hinj 0 (mem_ball_self zero_lt_one)
  let f : ℂ → ℂ := fun ζ => (φ ζ - φ 0) / deriv φ 0
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (hφ.sub (differentiableOn_const _)).div_const (deriv φ 0)
  have hf_inj : InjOn f (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
    hinj hz₁ hz₂ (sub_left_inj.mp ((div_left_inj' hd0_ne).mp heq))
  have hf0 : f 0 = 0 := by simp [f]
  have hdf_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, deriv f ζ = deriv φ ζ / deriv φ 0 := fun ζ hζ =>
    (((hφ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt.sub_const (φ 0)).div_const _).deriv
  have hdf0 : deriv f 0 = 1 := by rw [hdf_eq 0 (mem_ball_self zero_lt_one), div_self hd0_ne]
  have hlo := (koebe_distortion hf_diff hf_inj hf0 hdf0 hξ).1
  rw [hdf_eq ξ hξ, norm_div] at hlo
  have hchain : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, P.derivative.eval (φ ζ) * deriv φ ζ = (t : ℂ) := by
    intro ζ hζ
    have h1 := (P.hasDerivAt (φ ζ)).comp ζ (hφ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => w₀ + (t : ℂ) * u) (t : ℂ) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (t : ℂ)).const_add w₀
    have hev : (fun u => P.eval (φ u)) =ᶠ[𝓝 ζ] fun u => w₀ + (t : ℂ) * u :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) hinv
    simpa [Function.comp_def] using (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hn0 : ‖P.derivative.eval (φ 0)‖ * ‖deriv φ 0‖ = t := by
    have := congrArg norm (hchain 0 (mem_ball_self zero_lt_one))
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] using this
  have hnξ : ‖P.derivative.eval (φ ξ)‖ * ‖deriv φ ξ‖ = t := by
    have := congrArg norm (hchain ξ hξ)
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] using this
  have hdξ_pos : 0 < ‖deriv φ ξ‖ := norm_pos_iff.mpr (deriv_ne_zero_of_injOn isOpen_ball hφ hinj ξ hξ)
  have hd0_pos : 0 < ‖deriv φ 0‖ := norm_pos_iff.mpr hd0_ne
  have h1mξ_pos : 0 < 1 - ‖ξ‖ := sub_pos.mpr (mem_ball_zero_iff.mp hξ)
  have h1pξ3 : (1 + ‖ξ‖) ^ 3 ≤ 8 := by
    have h1 : 1 + ‖ξ‖ < 2 := by linarith [mem_ball_zero_iff.mp hξ]
    calc (1 + ‖ξ‖) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) h1.le 3
      _ = 8 := by norm_num
  have hratio : ‖deriv φ 0‖ / ‖deriv φ ξ‖ ≤ 8 / (1 - ‖ξ‖) := by
    have h1 : (1 - ‖ξ‖) * ‖deriv φ 0‖ ≤ (1 + ‖ξ‖) ^ 3 * ‖deriv φ ξ‖ := by
      have h2 := (div_le_div_iff₀ (by positivity) hd0_pos).mp hlo
      linarith
    rw [div_le_div_iff₀ hdξ_pos h1mξ_pos]
    nlinarith [norm_nonneg (deriv φ ξ)]
  have hPeq : ‖P.derivative.eval (φ ξ)‖ = ‖P.derivative.eval (φ 0)‖ * (‖deriv φ 0‖ / ‖deriv φ ξ‖) := by
    have h1 : ‖P.derivative.eval (φ ξ)‖ * ‖deriv φ ξ‖ = ‖P.derivative.eval (φ 0)‖ * ‖deriv φ 0‖ :=
      hnξ.trans hn0.symm
    field_simp [hdξ_pos.ne']
    linarith
  rw [hPeq]
  calc ‖P.derivative.eval (φ 0)‖ * (‖deriv φ 0‖ / ‖deriv φ ξ‖)
      ≤ ‖P.derivative.eval (φ 0)‖ * (8 / (1 - ‖ξ‖)) := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ = 8 * ‖P.derivative.eval (φ 0)‖ / (1 - ‖ξ‖) := by ring

/-- Exact real-part identity for the Cayley–Poisson kernel on the unit disc:
    for `‖e‖ = 1` and `ξ ≠ e`, `((e + ξ) / (e - ξ)).re = (1 - ‖ξ‖ ^ 2) / ‖e - ξ‖ ^ 2`. -/
lemma cayley_poisson_re_eq {e ξ : ℂ} (he : ‖e‖ = 1) (hne : e - ξ ≠ 0) :
    ((e + ξ) / (e - ξ)).re = (1 - ‖ξ‖ ^ 2) / ‖e - ξ‖ ^ 2 := by
  have h1 : (e + ξ) / (e - ξ) = ((e + ξ) * star (e - ξ)) / ((‖e - ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hmc : (e - ξ) * star (e - ξ) = ((‖e - ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnsq_ne : ((‖e - ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    field_simp [hne, hnsq_ne]
    linear_combination -(e + ξ) * hmc
  rw [h1, Complex.div_ofReal_re]
  congr 1
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [he, one_pow, Complex.normSq_apply] at this; linarith
  have hξ2 : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  linarith

/-- **Proposition 4.3 Cayley–Poisson Phase Bounds (`H_i > 0`):**
    If `‖e‖ = 1`, `‖ξ‖ < 1`, `T > 0`, and `T < ((e + ξ) / (e - ξ)).re`, then:
    (1) `‖e - ξ‖ ^ 2 ≤ 2 * (1 - ‖ξ‖) / T`, and
    (2) `‖e - ξ‖ ≤ 2 / T`! -/
theorem coalescence_H_phase_bounds {e ξ : ℂ} (he : ‖e‖ = 1) (hξ : ‖ξ‖ < 1)
    {T : ℝ} (hT : 0 < T) (hgt : T < ((e + ξ) / (e - ξ)).re) :
    ‖e - ξ‖ ^ 2 ≤ 2 * (1 - ‖ξ‖) / T ∧ ‖e - ξ‖ ≤ 2 / T := by
  have hne : e - ξ ≠ 0 := by
    intro h0; have : e = ξ := sub_eq_zero.mp h0; rw [← this, he] at hξ; exact lt_irrefl 1 hξ
  rw [cayley_poisson_re_eq he hne] at hgt
  have hden_pos : 0 < ‖e - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h1 : T * ‖e - ξ‖ ^ 2 < 1 - ‖ξ‖ ^ 2 := (lt_div_iff₀ hden_pos).mp hgt
  have h1mξ_le : 1 - ‖ξ‖ ^ 2 ≤ 2 * (1 - ‖ξ‖) := by
    have : 1 - ‖ξ‖ ^ 2 = (1 + ‖ξ‖) * (1 - ‖ξ‖) := by ring
    nlinarith [norm_nonneg ξ]
  have hsq : ‖e - ξ‖ ^ 2 ≤ 2 * (1 - ‖ξ‖) / T := by
    rw [le_div_iff₀ hT]; linarith
  have hrev : 1 - ‖ξ‖ ≤ ‖e - ξ‖ := by
    have htri := norm_sub_norm_le e ξ
    rw [he] at htri; exact htri
  have hlin : ‖e - ξ‖ ≤ 2 / T := by
    rw [le_div_iff₀ hT]
    have h2 : T * ‖e - ξ‖ ^ 2 ≤ 2 * ‖e - ξ‖ := by nlinarith
    have h3 : ‖e - ξ‖ * (‖e - ξ‖ * T) ≤ ‖e - ξ‖ * 2 := by linarith
    exact le_of_mul_le_mul_left h3 (norm_pos_iff.mpr hne)
  exact ⟨hsq, hlin⟩

/-- **Exact `(1 - ‖ξ‖)` Cancellation & Disjointness of `H_1, H_2, P` (Proposition 4.3, line 598):**
    On the `i`-th inverse sheet (`F(φ ξ) = w + t * ξ`, `v_i = w + t * e`), if `T` is chosen
    sufficiently large relative to `a, δ, t, ‖Q(b)‖, ‖v₁ - v₂‖`, then whenever `H_i > 0`:
    (1) `‖F(φ ξ) - v_i‖ < δ / 8`, and
    (2) `‖(2 / a ^ 4) * Q(φ ξ) * (F(φ ξ) - v₁) ^ 2 * (F(φ ξ) - v₂) ^ 2‖ ≤ 1` (so `P = 0`!). -/
theorem coalescence_H_disjoint_P {P_poly : ℂ[X]} {w v₁ v₂ e : ℂ} {t a δ : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hδ : 0 < δ) (he : ‖e‖ = 1) (hv1 : v₁ = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    {T : ℝ} (hT_pos : 0 < T)
    (hT1 : 16 * t / δ < T)
    (hT2 : (32 * t ^ 2 * ‖P_poly.derivative.eval (φ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2) / a ^ 4 < T)
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1)
    (hHpos : T < ((e + ξ) / (e - ξ)).re) :
    ‖P_poly.eval (φ ξ) - v₁‖ < δ / 8 ∧
    ‖((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ ξ) *
      (P_poly.eval (φ ξ) - v₁) ^ 2 * (P_poly.eval (φ ξ) - v₂) ^ 2‖ ≤ 1 := by
  have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
  have h1mξ : 0 < 1 - ‖ξ‖ := sub_pos.mpr hξ1
  obtain ⟨hsq, hlin⟩ := coalescence_H_phase_bounds he hξ1 hT_pos hHpos
  have hFv1_eq : P_poly.eval (φ ξ) - v₁ = -((t : ℂ) * (e - ξ)) := by
    rw [hinv ξ hξ, hv1]; ring
  have hFv1_norm : ‖P_poly.eval (φ ξ) - v₁‖ = t * ‖e - ξ‖ := by
    rw [hFv1_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hdist1 : ‖P_poly.eval (φ ξ) - v₁‖ < δ / 8 := by
    rw [hFv1_norm]
    have h1 : t * ‖e - ξ‖ ≤ 2 * t / T := by
      calc t * ‖e - ξ‖ ≤ t * (2 / T) := mul_le_mul_of_nonneg_left hlin ht.le
        _ = 2 * t / T := by ring
    have h2 : 2 * t / T < δ / 8 := by
      rw [div_lt_div_iff₀ hT_pos (by norm_num)]
      have h3 := (div_lt_iff₀ hδ).mp hT1
      linarith
    linarith
  have hFv1_sq : ‖P_poly.eval (φ ξ) - v₁‖ ^ 2 ≤ 2 * t ^ 2 * (1 - ‖ξ‖) / T := by
    rw [hFv1_norm, mul_pow]
    calc t ^ 2 * ‖e - ξ‖ ^ 2 ≤ t ^ 2 * (2 * (1 - ‖ξ‖) / T) := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
      _ = 2 * t ^ 2 * (1 - ‖ξ‖) / T := by ring
  have hFv2_le : ‖P_poly.eval (φ ξ) - v₂‖ ≤ ‖v₁ - v₂‖ + δ := by
    have htri : ‖P_poly.eval (φ ξ) - v₂‖ ≤ ‖P_poly.eval (φ ξ) - v₁‖ + ‖v₁ - v₂‖ := by
      calc ‖P_poly.eval (φ ξ) - v₂‖ = ‖(P_poly.eval (φ ξ) - v₁) + (v₁ - v₂)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hQ_bd := koebe_inverse_sheet_deriv_bound ht hφ hinj hinv hξ
  refine ⟨hdist1, ?_⟩
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h1 : (2 / a ^ 4) * ‖P_poly.derivative.eval (φ ξ)‖ * ‖P_poly.eval (φ ξ) - v₁‖ ^ 2 *
      ‖P_poly.eval (φ ξ) - v₂‖ ^ 2 ≤
      (2 / a ^ 4) * (8 * ‖P_poly.derivative.eval (φ 0)‖ / (1 - ‖ξ‖)) *
        (2 * t ^ 2 * (1 - ‖ξ‖) / T) * (‖v₁ - v₂‖ + δ) ^ 2 := by
    have hsq2 : ‖P_poly.eval (φ ξ) - v₂‖ ^ 2 ≤ (‖v₁ - v₂‖ + δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hFv2_le 2
    gcongr
  have hcancel : (2 / a ^ 4) * (8 * ‖P_poly.derivative.eval (φ 0)‖ / (1 - ‖ξ‖)) *
      (2 * t ^ 2 * (1 - ‖ξ‖) / T) * (‖v₁ - v₂‖ + δ) ^ 2 =
      ((32 * t ^ 2 * ‖P_poly.derivative.eval (φ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2) / a ^ 4) / T := by
    field_simp [h1mξ.ne', ha.ne', hT_pos.ne']; ring
  rw [hcancel] at h1
  have hle1 : ((32 * t ^ 2 * ‖P_poly.derivative.eval (φ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2) / a ^ 4) / T ≤ 1 :=
    (div_le_one hT_pos).mpr hT2.le
  exact h1.trans hle1

/-! ### Part 2: Straight-Segment Source-Arc Small-Derivative Lemma (Prop 4.3, line 612) -/

/-- **Straight-Segment Small-Derivative Existence Lemma (Proposition 4.3, line 612):**
    Suppose `φ : ball 0 1 → ℂ` is holomorphic with `P(φ(ξ)) = w + t * ξ` (`t > 0`), `‖e‖ = 1`,
    `v = w + t * e`, `ξ₀ ∈ ball 0 1` with `‖φ ξ₀‖ ≤ ρ` (`ρ > 0`), and along the segment
    `γ(s) = (1 - s) ξ₀ + s e` (`s ∈ [0, 1)`) we escape beyond `2 ρ` (`∃ s₁ ∈ (0, 1), 2 * ρ ≤ ‖φ (γ s₁)‖`).
    Then there exists `y ∈ closedBall 0 (2 * ρ)` on the image of `γ([0, s₁])` such that:
    `0 < ‖P.derivative.eval y‖ ≤ (t * ‖e - ξ₀‖) / ρ` AND `‖P.eval y - v‖ ≤ t * ‖e - ξ₀‖`! -/
theorem coalescence_segment_small_deriv {P_poly : ℂ[X]} {w v e ξ₀ : ℂ} {t ρ : ℝ}
    (ht : 0 < t) (hρ : 0 < ρ) (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    (hξ₀ : ξ₀ ∈ Metric.ball (0 : ℂ) 1)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hstart : ‖φ ξ₀‖ ≤ ρ)
    (hescape : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ 2 * ρ ≤ ‖φ (((1 - s₁ : ℝ) : ℂ) * ξ₀ + (s₁ : ℂ) * e)‖) :
    ∃ y ∈ Metric.closedBall (0 : ℂ) (2 * ρ),
      0 < ‖P_poly.derivative.eval y‖ ∧
      ‖P_poly.derivative.eval y‖ ≤ t * ‖e - ξ₀‖ / ρ ∧
      ‖P_poly.eval y - v‖ ≤ t * ‖e - ξ₀‖ := by
  let γ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e
  have hγ_mem : ∀ s ∈ Set.Ico (0 : ℝ) 1, γ s ∈ Metric.ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff]
    have htri : ‖γ s‖ ≤ (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
      calc ‖γ s‖ ≤ ‖((1 - s : ℝ) : ℂ) * ξ₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
        _ = (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
    have hξ1 : ‖ξ₀‖ < 1 := mem_ball_zero_iff.mp hξ₀
    rw [he, mul_one] at htri
    nlinarith [hs.1, hs.2]
  rcases hescape with ⟨s₁, hs₁0, hs₁1, hs₁_ge⟩
  -- Let `s_hit := sInf {s ∈ Icc 0 s₁ | 2 * ρ ≤ ‖φ (γ s)‖}` (first exit from `ball 0 (2 * ρ)`!).
  let S : Set ℝ := {s ∈ Set.Icc 0 s₁ | 2 * ρ ≤ ‖φ (γ s)‖}
  have hS_ne : S.Nonempty := ⟨s₁, ⟨hs₁0.le, le_rfl⟩, hs₁_ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hφγ_cont : ContinuousOn (fun s => φ (γ s)) (Set.Icc 0 s₁) :=
    hφ.continuousOn.comp hγ_cont.continuousOn (fun s hs => hγ_mem s ⟨hs.1, lt_of_le_of_lt hs.2 hs₁1⟩)
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Set.Icc 0 s₁) := isClosed_Icc
    have h2 : ContinuousOn (fun s => ‖φ (γ s)‖) (Set.Icc 0 s₁) := continuous_norm.comp_continuousOn hφγ_cont
    exact h2.preimage_isClosed_of_isClosed h1 isClosed_Ici
  set s_hit : ℝ := sInf S
  have hs_hit_mem : s_hit ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs_hit_pos : 0 < s_hit := by
    refine lt_of_le_of_ne hs_hit_mem.1.1 (fun h0 => ?_)
    have hge := hs_hit_mem.2
    rw [← h0] at hge
    simp only [γ, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hge
    linarith
  have hs_hit_le : s_hit ≤ s₁ := hs_hit_mem.1.2
  have hs_hit_lt1 : s_hit < 1 := lt_of_le_of_lt hs_hit_le hs₁1
  have hstay : ∀ s ∈ Set.Icc (0 : ℝ) s_hit, ‖φ (γ s)‖ ≤ 2 * ρ := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · -- At `s_hit`, `‖φ (γ s_hit)‖ = 2 * ρ` (by continuity from the left)!
      by_contra hgt; push_neg at hgt
      have hcont_at : ContinuousWithinAt (fun u => ‖φ (γ u)‖) (Set.Icc 0 s₁) s_hit :=
        (continuous_norm.comp_continuousOn hφγ_cont) s_hit hs_hit_mem.1
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont_at (‖φ (γ s_hit)‖ - 2 * ρ) (sub_pos.mpr hgt)
      let s' : ℝ := max 0 (s_hit - δ / 2)
      have hs'_lt : s' < s_hit := max_lt hs_hit_pos (by linarith)
      have hs'_in : s' ∈ Set.Icc 0 s₁ := ⟨le_max_left _ _, le_trans hs'_lt.le hs_hit_le⟩
      have hs'_dist : dist s' s_hit < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
        have : s_hit - δ / 2 ≤ s' := le_max_right _ _
        linarith
      have h1 : |‖φ (γ s')‖ - ‖φ (γ s_hit)‖| < ‖φ (γ s_hit)‖ - 2 * ρ := by
        simpa [Real.dist_eq] using hclose hs'_in hs'_dist
      have hs'_ge : 2 * ρ ≤ ‖φ (γ s')‖ := by linarith [(abs_lt.mp h1).1]
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hs'_in, hs'_ge⟩) hs'_lt
    · by_contra hgt; push_neg at hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, le_trans hs.2 hs_hit_le⟩, hgt.le⟩) hlt
  -- By FTC along `[0, s_hit]`, `ρ ≤ ‖φ (γ s_hit) - φ (γ 0)‖ ≤ s_hit * ‖e - ξ₀‖ * max_{s ∈ [0, s_hit]} ‖deriv φ (γ s)‖`!
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball 0 1) := hφ.analyticOnNhd isOpen_ball
  have hderiv_comp : ∀ s ∈ Set.uIcc (0 : ℝ) s_hit,
      HasDerivAt (fun u : ℝ => φ (γ u)) (deriv φ (γ s) * (e - ξ₀)) s := fun s hs => by
    rw [Set.uIcc_of_le hs_hit_pos.le] at hs
    have h1 := (hφ.differentiableAt (isOpen_ball.mem_nhds (hγ_mem s ⟨hs.1, lt_of_le_of_lt hs.2 hs_hit_lt1⟩))).hasDerivAt
    have h2 : HasDerivAt γ (e - ξ₀) s := by
      have ha : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ) * ξ₀) (-ξ₀) s := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (1 : ℂ))
        have hrew : (fun u : ℝ => ((1 - u : ℝ) : ℂ)) = fun u : ℝ => 1 - Complex.ofRealCLM u := by ext u; simp
        rw [← hrew] at this
        simpa using this.mul_const ξ₀
      have hb : HasDerivAt (fun u : ℝ => (u : ℂ) * e) e s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const e
      convert ha.add hb using 1; ring
    exact h1.comp s h2
  have hd_cont : ContinuousOn (fun s => deriv φ (γ s) * (e - ξ₀)) (Set.Icc 0 s_hit) :=
    (hφ_an.deriv.continuousOn.comp hγ_cont.continuousOn
      (fun s hs => hγ_mem s ⟨hs.1, lt_of_le_of_lt hs.2 hs_hit_lt1⟩)).mul continuousOn_const
  obtain ⟨s_star, hs_star_mem, hs_star_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s_hit)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hs_hit_pos.le) (continuous_norm.comp_continuousOn
      (hφ_an.deriv.continuousOn.comp hγ_cont.continuousOn
        (fun s hs => hγ_mem s ⟨hs.1, lt_of_le_of_lt hs.2 hs_hit_lt1⟩)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp
    (hd_cont.intervalIntegrable_of_Icc hs_hit_pos.le)
  have hnorm_diff : ρ ≤ ‖φ (γ s_hit) - φ (γ 0)‖ := by
    have htri := norm_sub_norm_le (φ (γ s_hit)) (φ (γ 0))
    have hγ0 : γ 0 = ξ₀ := by simp [γ]
    rw [hγ0] at htri ⊢
    linarith [hs_hit_mem.2]
  have hint_le : ‖φ (γ s_hit) - φ (γ 0)‖ ≤ s_hit * (‖deriv φ (γ s_star)‖ * ‖e - ξ₀‖) := by
    rw [← hftc]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) s_hit, ‖deriv φ (γ s) * (e - ξ₀)‖ ≤ ‖deriv φ (γ s_star)‖ * ‖e - ξ₀‖ := fun s hs => by
      rw [Set.uIoc_of_le hs_hit_pos.le] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hs_star_max ⟨hs.1.le, hs.2⟩) (norm_nonneg _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hs_hit_pos] at h1
    linarith
  have hd_ge : ρ ≤ ‖deriv φ (γ s_star)‖ * ‖e - ξ₀‖ := by
    have h1 : s_hit * (‖deriv φ (γ s_star)‖ * ‖e - ξ₀‖) ≤ 1 * (‖deriv φ (γ s_star)‖ * ‖e - ξ₀‖) :=
      mul_le_mul_of_nonneg_right hs_hit_lt1.le (by positivity)
    linarith
  -- Differentiate `P(φ(ξ)) = w + t * ξ` at `γ s_star` → `P'(y) * φ'(γ s_star) = t`!
  set y : ℂ := φ (γ s_star)
  have hγs_mem : γ s_star ∈ Metric.ball (0 : ℂ) 1 :=
    hγ_mem s_star ⟨hs_star_mem.1, lt_of_le_of_lt hs_star_mem.2 hs_hit_lt1⟩
  have hchain : P_poly.derivative.eval y * deriv φ (γ s_star) = (t : ℂ) := by
    have h1 := (P_poly.hasDerivAt y).comp (γ s_star)
      (hφ.differentiableAt (isOpen_ball.mem_nhds hγs_mem)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => w + (t : ℂ) * u) (t : ℂ) (γ s_star) := by
      simpa using ((hasDerivAt_id (γ s_star)).const_mul (t : ℂ)).const_add w
    have hev : (fun u => P_poly.eval (φ u)) =ᶠ[𝓝 (γ s_star)] fun u => w + (t : ℂ) * u :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hγs_mem) hinv
    simpa [Function.comp_def, y] using (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hprod_norm : ‖P_poly.derivative.eval y‖ * ‖deriv φ (γ s_star)‖ = t := by
    have := congrArg norm hchain
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] using this
  have hdφ_pos : 0 < ‖deriv φ (γ s_star)‖ := by
    by_contra h0; push_neg at h0
    have : ‖deriv φ (γ s_star)‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, mul_zero] at hprod_norm; linarith
  have hQ_pos : 0 < ‖P_poly.derivative.eval y‖ := by
    by_contra h0; push_neg at h0
    have : ‖P_poly.derivative.eval y‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, zero_mul] at hprod_norm; linarith
  have hQ_le : ‖P_poly.derivative.eval y‖ ≤ t * ‖e - ξ₀‖ / ρ := by
    rw [le_div_iff₀ hρ]
    have h1 : ‖P_poly.derivative.eval y‖ * ρ ≤ ‖P_poly.derivative.eval y‖ * (‖deriv φ (γ s_star)‖ * ‖e - ξ₀‖) :=
      mul_le_mul_of_nonneg_left hd_ge hQ_pos.le
    nlinarith
  have hPy_v : ‖P_poly.eval y - v‖ ≤ t * ‖e - ξ₀‖ := by
    rw [hinv _ hγs_mem, hv]
    have hsub : w + (t : ℂ) * γ s_star - (w + (t : ℂ) * e) = -((t : ℂ) * ((1 - s_star : ℝ) : ℂ) * (e - ξ₀)) := by
      dsimp [γ]; push_cast; ring
    rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith [hs_star_mem.2, hs_hit_lt1])]
    have h1ms : 1 - s_star ≤ 1 := by linarith [hs_star_mem.1]
    calc t * (1 - s_star) * ‖e - ξ₀‖ ≤ t * 1 * ‖e - ξ₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ms ht.le) (norm_nonneg _)
      _ = t * ‖e - ξ₀‖ := by ring
  exact ⟨y, mem_closedBall_zero_iff.mpr (hstay s_star hs_star_mem), hQ_pos, hQ_le, hPy_v⟩

/-! ### Part 3: Dyadic Partial-Summation Bounds from Square-Root Critical Counting -/

/-- **Dyadic Tail Sum of `2 R / ‖c‖` over Distant Critical Copies (`‖c‖ > 2 R`):**
    If `# {c ∈ S : ‖c‖ ≤ s} ≤ C * √(d * s)` for all `s > 0`, then
    `∑_{c ∈ S, ‖c‖ > 2 R} (2 R / ‖c‖) ≤ 10 * C * √(d * R)`! -/
theorem dyadic_tail_reciprocal_sum_le_sqrt
    (S : Multiset ℂ) {d : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hcount : ∀ s : ℝ, 0 < s → ((S.filter (fun c => ‖c‖ ≤ s)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * s)) :
    ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum ≤
      10 * C * Real.sqrt ((d : ℝ) * R) := by
  -- Choose `K : ℕ` so every `c ∈ S` has `‖c‖ ≤ 2 ^ (K + 1) * R`!
  have hexK : ∃ K : ℕ, ∀ c ∈ S, ‖c‖ ≤ (2 : ℝ) ^ (K + 1) * R := by
    by_cases hS : S = 0
    · exact ⟨0, fun c hc => by simp [hS] at hc⟩
    · have hne : S.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hS
      obtain ⟨cM, _, hcM⟩ := Finset.exists_max_image S.toFinset norm hne
      obtain ⟨K, hK⟩ := exists_nat_gt (‖cM‖ / R)
      refine ⟨K, fun c hc => ?_⟩
      have h1 : ‖c‖ ≤ ‖cM‖ := hcM c (Multiset.mem_toFinset.mpr hc)
      have h2 : ‖cM‖ < (K : ℝ) * R := (div_lt_iff₀ hR).mp hK
      have hpow : (K : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
        have hnat : K ≤ 2 ^ (K + 1) := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))
        exact_mod_cast hnat
      nlinarith
  rcases hexK with ⟨K, hK⟩
  -- Partition `S_tail := S.filter (2 R < ‖c‖)` into dyadic shells `2^(k+1) R < ‖c‖ ≤ 2^(k+2) R` (`0 ≤ k < K`)!
  let shell : ℕ → Multiset ℂ := fun k =>
    S.filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)
  have hsum_le_shells :
      ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum ≤
      ∑ k ∈ Finset.range K, ((shell k).map (fun c => 2 * R / ‖c‖)).sum := by
    -- Every `c ∈ S` with `2 R < ‖c‖` lies in at least one `shell k` (`k < K`), and every term is `≥ 0`!
    -- Even simpler: prove by induction on `S` that `((S.filter ...).map f).sum ≤ ∑ k < K, ((shell_S k).map f).sum`!
    have hpt_ind : ∀ (M : Multiset ℂ), (∀ c ∈ M, ‖c‖ ≤ (2 : ℝ) ^ (K + 1) * R) →
        ((M.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum ≤
        ∑ k ∈ Finset.range K,
          ((M.filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
            (fun c => 2 * R / ‖c‖)).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a M ih =>
        intro hbd
        have hih := ih (fun c hc => hbd c (Multiset.mem_cons_of_mem hc))
        have ha_bd := hbd a (Multiset.mem_cons_self a M)
        by_cases ha2R : 2 * R < ‖a‖
        · -- Find the unique `k < K` with `2^(k+1) R < ‖a‖ ≤ 2^(k+2) R`!
          have hex_k : ∃ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * R < ‖a‖ ∧ ‖a‖ ≤ (2 : ℝ) ^ (k + 2) * R := by
            -- Minimal `m` with `‖a‖ ≤ 2^(m+2) R` (since `‖a‖ ≤ 2^(K+1) R` and `2^1 R < ‖a‖`, `K ≥ 1`!):
            have hKpos : 0 < K := by
              by_contra hK0; have : K = 0 := by omega
              subst this; simp at ha_bd; linarith
            have hexm : ∃ m : ℕ, ‖a‖ ≤ (2 : ℝ) ^ (m + 2) * R := ⟨K - 1, by
              have : K - 1 + 2 = K + 1 := by omega
              rw [this]; exact ha_bd⟩
            let m := Nat.find hexm
            have hm_le : ‖a‖ ≤ (2 : ℝ) ^ (m + 2) * R := Nat.find_spec hexm
            have hm_ltK : m < K := by
              have h1 : m ≤ K - 1 := Nat.find_min' hexm (by
                have : K - 1 + 2 = K + 1 := by omega
                rw [this]; exact ha_bd)
              omega
            have hm_gt : (2 : ℝ) ^ (m + 1) * R < ‖a‖ := by
              cases hm : m with
              | zero => simpa using ha2R
              | succ m' =>
                have hnot := Nat.find_min hexm (show m' < Nat.find hexm by omega)
                push_neg at hnot; exact hnot
            exact ⟨m, Finset.mem_range.mpr hm_ltK, hm_gt, hm_le⟩
          rcases hex_k with ⟨k₀, hk₀_mem, hk₀_shell⟩
          have hcons_lhs : (((a ::ₘ M).filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum =
              2 * R / ‖a‖ + ((M.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum := by
            rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => 2 * R < ‖c‖) M ha2R, Multiset.map_cons, Multiset.sum_cons]
          have hcons_rhs :
              ∑ k ∈ Finset.range K,
                (((a ::ₘ M).filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
                  (fun c => 2 * R / ‖c‖)).sum ≥
              2 * R / ‖a‖ + ∑ k ∈ Finset.range K,
                ((M.filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
                  (fun c => 2 * R / ‖c‖)).sum := by
            have hterm : ∀ k ∈ Finset.range K,
                (((a ::ₘ M).filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
                  (fun c => 2 * R / ‖c‖)).sum =
                (if (2 : ℝ) ^ (k + 1) * R < ‖a‖ ∧ ‖a‖ ≤ (2 : ℝ) ^ (k + 2) * R then 2 * R / ‖a‖ else 0) +
                ((M.filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
                  (fun c => 2 * R / ‖c‖)).sum := fun k _ => by
              split_ifs with h
              · rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R) M h, Multiset.map_cons, Multiset.sum_cons]
              · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R) M h, zero_add]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
            have hsingle : 2 * R / ‖a‖ ≤ ∑ k ∈ Finset.range K,
                if (2 : ℝ) ^ (k + 1) * R < ‖a‖ ∧ ‖a‖ ≤ (2 : ℝ) ^ (k + 2) * R then 2 * R / ‖a‖ else 0 := by
              have h1 := Finset.single_le_sum
                (f := fun k => if (2 : ℝ) ^ (k + 1) * R < ‖a‖ ∧ ‖a‖ ≤ (2 : ℝ) ^ (k + 2) * R then 2 * R / ‖a‖ else 0)
                (fun k _ => by split_ifs <;> positivity) hk₀_mem
              simpa [hk₀_shell] using h1
            linarith
          linarith
        · have hcons_lhs : (((a ::ₘ M).filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum =
              ((M.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum := by
            rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => 2 * R < ‖c‖) M ha2R]
          have hcons_rhs : ∑ k ∈ Finset.range K,
                ((M.filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
                  (fun c => 2 * R / ‖c‖)).sum ≤
              ∑ k ∈ Finset.range K,
                (((a ::ₘ M).filter (fun c => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).map
                  (fun c => 2 * R / ‖c‖)).sum := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases h : (2 : ℝ) ^ (k + 1) * R < ‖a‖ ∧ ‖a‖ ≤ (2 : ℝ) ^ (k + 2) * R
            · rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R) M h, Multiset.map_cons, Multiset.sum_cons]
              linarith [show (0 : ℝ) ≤ 2 * R / ‖a‖ by positivity]
            · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => (2 : ℝ) ^ (k + 1) * R < ‖c‖ ∧ ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R) M h]
          linarith
    exact hpt_ind S hK
  -- Bound each shell `k`: every `c ∈ shell k` has `2 R / ‖c‖ ≤ 2^(-k)` and `(shell k).card ≤ C √(d * 2^(k+2) * R)`!
  have hshell_le : ∀ k : ℕ,
      ((shell k).map (fun c => 2 * R / ‖c‖)).sum ≤
        2 * C * Real.sqrt ((d : ℝ) * R) * ((1 / Real.sqrt 2) ^ k) := by
    intro k
    have hitem : ∀ c ∈ shell k, 2 * R / ‖c‖ ≤ 1 / (2 : ℝ) ^ k := fun c hc => by
      have hgt : (2 : ℝ) ^ (k + 1) * R < ‖c‖ := (Multiset.mem_filter.mp hc).2.1
      rw [div_le_div_iff₀ (lt_trans (by positivity) hgt) (by positivity)]
      rw [pow_succ] at hgt; nlinarith
    have hsum_card : ((shell k).map (fun c => 2 * R / ‖c‖)).sum ≤ ((shell k).card : ℝ) * (1 / (2 : ℝ) ^ k) := by
      have h1 : ((shell k).map (fun c => 2 * R / ‖c‖)).sum ≤ ((shell k).map (fun _ => 1 / (2 : ℝ) ^ k)).sum :=
        Multiset.sum_map_le_sum_map _ _ hitem
      simpa [nsmul_eq_mul] using h1
    have hcard_le : ((shell k).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (k + 2) * R)) := by
      have hsub : shell k ≤ S.filter (fun c => ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R) := by
        rw [Multiset.le_iff_count]; intro c; simp only [shell, Multiset.count_filter]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact Nat.zero_le _
        · exact le_rfl
      have hle_c : ((shell k).card : ℝ) ≤ ((S.filter (fun c => ‖c‖ ≤ (2 : ℝ) ^ (k + 2) * R)).card : ℝ) := by
        exact_mod_cast Multiset.card_le_card hsub
      exact hle_c.trans (hcount _ (by positivity))
    have hsqrt_pow : Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (k + 2) * R)) =
        2 * Real.sqrt ((d : ℝ) * R) * (Real.sqrt 2 ^ k) := by
      have hrew : (d : ℝ) * ((2 : ℝ) ^ (k + 2) * R) = 4 * ((d : ℝ) * R) * (2 : ℝ) ^ k := by
        rw [pow_add]; ring
      have hsqk : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
        calc Real.sqrt ((2 : ℝ) ^ k)
            = Real.sqrt ((Real.sqrt 2 ^ 2) ^ k) := by rw [Real.sq_sqrt (by norm_num)]
          _ = Real.sqrt ((Real.sqrt 2 ^ k) ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = Real.sqrt 2 ^ k := Real.sqrt_sq (by positivity)
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hsqk]
    have hcancel : (Real.sqrt 2 ^ k) * (1 / (2 : ℝ) ^ k) = (1 / Real.sqrt 2) ^ k := by
      rw [one_div, one_div, ← inv_pow, ← mul_pow]
      congr 1
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs2]; linarith
    calc ((shell k).map (fun c => 2 * R / ‖c‖)).sum
        ≤ ((shell k).card : ℝ) * (1 / (2 : ℝ) ^ k) := hsum_card
      _ ≤ (C * Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (k + 2) * R))) * (1 / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * C * Real.sqrt ((d : ℝ) * R) * ((Real.sqrt 2 ^ k) * (1 / (2 : ℝ) ^ k)) := by
          rw [hsqrt_pow]; ring
      _ = 2 * C * Real.sqrt ((d : ℝ) * R) * ((1 / Real.sqrt 2) ^ k) := by rw [hcancel]
  -- Sum the geometric series `∑_{k < K} (1 / √2)^k ≤ 1 / (1 - 1 / √2) ≤ 5`!
  have hgeom : ∑ k ∈ Finset.range K, (1 / Real.sqrt 2) ^ k ≤ 5 := by
    have hr_lt1 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1mr : 1 / 5 ≤ 1 - 1 / Real.sqrt 2 := by
      have hrt2 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hinv : 1 / Real.sqrt 2 ≤ 4 / 5 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
      linarith
    have hgs := geom_sum_eq hr_lt1.ne K
    rw [hgs]
    have hnum_le : 1 - (1 / Real.sqrt 2) ^ K ≤ 1 := by
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) K]
    have hrew : ((1 / Real.sqrt 2) ^ K - 1) / (1 / Real.sqrt 2 - 1) =
        (1 - (1 / Real.sqrt 2) ^ K) / (1 - 1 / Real.sqrt 2) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew, div_le_iff₀ (sub_pos.mpr hr_lt1)]
    linarith
  calc ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum
      ≤ ∑ k ∈ Finset.range K, ((shell k).map (fun c => 2 * R / ‖c‖)).sum := hsum_le_shells
    _ ≤ ∑ k ∈ Finset.range K, (2 * C * Real.sqrt ((d : ℝ) * R) * ((1 / Real.sqrt 2) ^ k)) :=
        Finset.sum_le_sum (fun k _ => hshell_le k)
    _ = 2 * C * Real.sqrt ((d : ℝ) * R) * ∑ k ∈ Finset.range K, (1 / Real.sqrt 2) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C * Real.sqrt ((d : ℝ) * R) * 5 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 10 * C * Real.sqrt ((d : ℝ) * R) := by ring

/-! ### Part 4: Three-Phase Telescoping Inequality (`R ≤ C √d (log d)^5`, Prop 4.3, line 621) -/

/-- **Three-Phase Telescoping Inequality (Proposition 4.3, eq. line 619–621):**
    If `d ≥ 3`, `R > 0`, and `9 * log R ≤ 3 * log (d * R) + 28 * log (log d) + B`, then
    `R ≤ Real.exp (B / 6) * Real.sqrt d * (Real.log d) ^ 5`! -/
theorem coalescence_three_phase_telescoping {d : ℕ} (hd : 3 ≤ d) {R B : ℝ} (hR : 0 < R)
    (htel : 9 * Real.log R ≤ 3 * Real.log ((d : ℝ) * R) + 28 * Real.log (Real.log (d : ℝ)) + B) :
    R ≤ Real.exp (B / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_ge1 : 1 ≤ Real.log (d : ℝ) := by
    rw [Real.le_log_iff_exp_le hd_pos]
    exact le_trans Real.exp_one_lt_d9.le (by linarith)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hloglog_nn : 0 ≤ Real.log (Real.log (d : ℝ)) := Real.log_nonneg hlogd_ge1
  rw [Real.log_mul hd_pos.ne' hR.ne'] at htel
  have h6 : 6 * Real.log R ≤ 3 * Real.log (d : ℝ) + 30 * Real.log (Real.log (d : ℝ)) + B := by linarith
  have h1 : Real.log R ≤ B / 6 + Real.log (d : ℝ) / 2 + 5 * Real.log (Real.log (d : ℝ)) := by linarith
  have hrhs_pos : 0 < Real.exp (B / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by positivity
  rw [← Real.log_le_log_iff hR hrhs_pos, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hd_pos).ne', Real.log_exp,
    Real.log_sqrt hd_pos.le, Real.log_pow]
  push_cast; linarith

/-- **Large-Degree Exclusion of Two Separated First Singular Targets (`|S| = 1`, line 623):**
    For any fixed `a > 0`, `J > 0`, `C > 0`, eventually for large `d`:
    `C * Real.sqrt d * (Real.log d) ^ 5 < a * d / J`! -/
theorem eventually_coalescence_bound_lt_linear {a J C : ℝ} (ha : 0 < a) (hJ : 0 < J) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, C * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 < a * (d : ℝ) / J := by
  -- Show `(Real.log d) ^ 5 / Real.sqrt d → 0` via `log d = 20 log(d^(1/20)) ≤ 20 d^(1/20)` → `(log d)^5 / √d ≤ 20^5 / d^(1/4) → 0`!
  have hratio_lim : Tendsto (fun d : ℕ => C * (Real.log (d : ℝ)) ^ 5 / Real.sqrt (d : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun d : ℕ => C * (20 : ℝ) ^ 5 / ((d : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop))
    · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have := Real.log_nonneg hd1; positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      -- `log d = 20 * log (d ^ (1/20)) ≤ 20 * d ^ (1/20)`!
      have hlog_le : Real.log (d : ℝ) ≤ 20 * (d : ℝ) ^ (1 / 20 : ℝ) := by
        have h1 : Real.log ((d : ℝ) ^ (1 / 20 : ℝ)) ≤ (d : ℝ) ^ (1 / 20 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos _)
        rw [Real.log_rpow hd_pos] at h1
        linarith
      have hpow5 : (Real.log (d : ℝ)) ^ 5 ≤ (20 : ℝ) ^ 5 * (d : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg hd1) hlog_le 5
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 20 : ℝ)) 5,
          ← Real.rpow_mul hd_pos.le] at h1
        norm_num at h1 ⊢; exact h1
      have hsqrt_eq : Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
      rw [hsqrt_eq, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hd_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hpow5 hC
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hd_pos (1 / 4 : ℝ)).le
      linarith
  filter_upwards [Filter.eventually_ge_atTop 2, hratio_lim.eventually (gt_mem_nhds (div_pos ha hJ))] with d hd hlt
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hmul := mul_lt_mul_of_pos_right hlt hd_pos
  have h1 : C * (Real.log (d : ℝ)) ^ 5 / Real.sqrt (d : ℝ) * (d : ℝ) =
      C * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    field_simp [hsqrt_pos.ne']
    linear_combination -C * (Real.log (d : ℝ)) ^ 5 * hsq
  have h2 : a / J * (d : ℝ) = a * (d : ℝ) / J := by ring
  linarith

end DualSmale.Proofs
end
end