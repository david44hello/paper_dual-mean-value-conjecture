/-
DualSmale — bounded-spread strictness algebraic and integral cores (Proposition 5.1).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Filter Set
open scoped Topology BigOperators Classical

/-- Extremal reciprocal modulus gain `|α_j| ≥ 1 + c_M v` in Proposition 5.1. -/
theorem prop_5_1_extremal_reciprocal_gain {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M)
    (α : Fin n → ℂ)
    (hmean : ((n : ℂ)⁻¹) * ∑ l : Fin n, α l = 1)
    (hbound : ∀ l, ‖α l‖ ≤ M) :
    let v : ℝ := ((n : ℝ)⁻¹) * ∑ l : Fin n, ‖α l - 1‖ ^ 2
    ∃ j : Fin n, (3 / 4 : ℝ) ≤ (α j).re ∧
      1 + v / (4 * (M + 1) ^ 2 + M + 2) ≤ ‖α j‖ := by
  dsimp only
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : ∑ l : Fin n, α l = (n : ℂ) := by
    have h1 := congr_arg (fun z : ℂ => (n : ℂ) * z) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hnC_ne, one_mul, mul_one] at h1
    exact h1
  have hsum_re : ∑ l : Fin n, (α l).re = (n : ℝ) := by
    have h1 := congr_arg Complex.re hsum_eq
    rw [Complex.re_sum, Complex.natCast_re] at h1
    exact h1
  set G : Finset (Fin n) := Finset.univ.filter (fun l => (3 / 4 : ℝ) ≤ (α l).re)
  set Gc : Finset (Fin n) := Finset.univ.filter (fun l => ¬ (3 / 4 : ℝ) ≤ (α l).re)
  have hG_ne : G.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall_lt : ∀ l : Fin n, (α l).re < 3 / 4 := by
      intro l
      by_contra hge
      have hmem : l ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ l, not_lt.mp hge⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty l hmem
    have hsum_lt : ∑ l : Fin n, (α l).re < ∑ _l : Fin n, (3 / 4 : ℝ) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun l _ => hall_lt l)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    linarith
  obtain ⟨j, hjG, hj_max⟩ := Finset.exists_max_image G (fun l => ‖α l‖) hG_ne
  set e : ℝ := ‖α j‖ - 1
  have hj_re : (3 / 4 : ℝ) ≤ (α j).re := (Finset.mem_filter.mp hjG).2
  have he_nonneg : 0 ≤ e := by
    by_contra hlt
    push Not at hlt
    have hall_lt1 : ∀ l : Fin n, (α l).re < 1 := by
      intro l
      by_cases hlG : l ∈ G
      · have h1 : (α l).re ≤ ‖α l‖ := Complex.re_le_norm (α l)
        have h2 : ‖α l‖ ≤ ‖α j‖ := hj_max l hlG
        linarith
      · have hnot : ¬ (3 / 4 : ℝ) ≤ (α l).re := fun h =>
          hlG (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        linarith [not_le.mp hnot]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun l _ => hall_lt1 l)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
    linarith
  have he_le_M : e ≤ M - 1 := by dsimp [e]; linarith [hbound j]
  have hsplit_sum : ∀ f : Fin n → ℝ, ∑ l : Fin n, f l = (∑ l ∈ G, f l) + (∑ l ∈ Gc, f l) := by
    intro f
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => (3 / 4 : ℝ) ≤ (α l).re) f).symm
  -- Balance of Re(α_l - 1): ∑_{Gc} (1 - Re α_l) = ∑_G (Re α_l - 1)
  have hbal : ∑ l ∈ Gc, (1 - (α l).re) = ∑ l ∈ G, ((α l).re - 1) := by
    have h0 : ∑ l : Fin n, ((α l).re - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_re]
      simp
    rw [hsplit_sum] at h0
    have hneg : ∑ l ∈ Gc, (1 - (α l).re) = -(∑ l ∈ Gc, ((α l).re - 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    linarith
  have hG_re_le : ∑ l ∈ G, ((α l).re - 1) ≤ (n : ℝ) * e := by
    have hterm : ∀ l ∈ G, (α l).re - 1 ≤ e := by
      intro l hl
      have h1 : (α l).re ≤ ‖α l‖ := Complex.re_le_norm (α l)
      have h2 : ‖α l‖ ≤ ‖α j‖ := hj_max l hl
      dsimp [e]; linarith
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (G.card : ℝ) ≤ (n : ℝ) := by
      have : G.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ G
      simpa using Nat.cast_le (α := ℝ).mpr this
    nlinarith
  have hGc_card : (Gc.card : ℝ) ≤ 4 * (n : ℝ) * e := by
    have hterm : ∀ l ∈ Gc, (1 / 4 : ℝ) ≤ 1 - (α l).re := by
      intro l hl
      have hnot := (Finset.mem_filter.mp hl).2
      linarith [not_le.mp hnot]
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hGc_re_nn : 0 ≤ ∑ l ∈ G, ((α l).re - 1) := by
    rw [← hbal]
    apply Finset.sum_nonneg
    intro l hl
    have hnot := (Finset.mem_filter.mp hl).2
    linarith [not_le.mp hnot]
  -- Bound ∑_G ‖α_l - 1‖² ≤ n * (M + 2) * e
  have hsum_G : ∑ l ∈ G, ‖α l - 1‖ ^ 2 ≤ (n : ℝ) * (M + 2) * e := by
    have hterm : ∀ l ∈ G, ‖α l - 1‖ ^ 2 ≤ (2 * e + e ^ 2) - 2 * ((α l).re - 1) := by
      intro l hl
      have hsq : ‖α l - 1‖ ^ 2 = ‖α l‖ ^ 2 - 2 * (α l).re + 1 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, sub_zero]
        ring
      have hnorm : ‖α l‖ ≤ 1 + e := by dsimp [e]; linarith [hj_max l hl]
      have hnorm_nn : 0 ≤ ‖α l‖ := norm_nonneg _
      have hsq_le : ‖α l‖ ^ 2 ≤ (1 + e) ^ 2 := by nlinarith
      linarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have hcard : (G.card : ℝ) ≤ (n : ℝ) := by
      have : G.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ G
      simpa using Nat.cast_le (α := ℝ).mpr this
    have h2e : 0 ≤ 2 * e + e ^ 2 := by positivity
    have h2e_le : 2 * e + e ^ 2 ≤ (M + 2) * e := by nlinarith
    nlinarith
  -- Bound ∑_{Gc} ‖α_l - 1‖² ≤ 4 * n * e * (M + 1)²
  have hsum_Gc : ∑ l ∈ Gc, ‖α l - 1‖ ^ 2 ≤ 4 * (n : ℝ) * e * (M + 1) ^ 2 := by
    have hterm : ∀ l ∈ Gc, ‖α l - 1‖ ^ 2 ≤ (M + 1) ^ 2 := by
      intro l _
      have h1 : ‖α l - 1‖ ≤ M + 1 := by
        calc
          ‖α l - 1‖ ≤ ‖α l‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ M + 1 := by rw [norm_one]; linarith [hbound l]
      have hnn : 0 ≤ ‖α l - 1‖ := norm_nonneg _
      nlinarith
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hM1_sq : 0 ≤ (M + 1) ^ 2 := sq_nonneg _
    nlinarith
  have htotal : ∑ l : Fin n, ‖α l - 1‖ ^ 2 ≤ (n : ℝ) * (4 * (M + 1) ^ 2 + M + 2) * e := by
    rw [hsplit_sum]
    linarith
  refine ⟨j, hj_re, ?_⟩
  have hden_pos : 0 < 4 * (M + 1) ^ 2 + M + 2 := by positivity
  have hv_le : ((n : ℝ)⁻¹) * (∑ l : Fin n, ‖α l - 1‖ ^ 2) ≤ (4 * (M + 1) ^ 2 + M + 2) * e := by
    have h1 := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr (le_of_lt hnR_pos))
    have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * (4 * (M + 1) ^ 2 + M + 2) * e) =
        (4 * (M + 1) ^ 2 + M + 2) * e := by
      field_simp [ne_of_gt hnR_pos]
    linarith
  have hdiv : (((n : ℝ)⁻¹) * ∑ l : Fin n, ‖α l - 1‖ ^ 2) / (4 * (M + 1) ^ 2 + M + 2) ≤ e :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  dsimp [e] at hdiv
  linarith

/-- Quadratic log factor upper bound `log |1 - t w| ≤ -t Re w + t² |w|² / 2` and exact
    comparison integral `∫₀¹ (1 - t β)^(d - 1) dt = (1 - (1 - β)^d) / (d β)` in Proposition 5.1. -/
theorem prop_5_1_log_factor_and_exact_J :
    (∀ (t : ℝ) (w : ℂ), 1 - (t : ℂ) * w ≠ 0 →
      Real.log ‖1 - (t : ℂ) * w‖ ≤ -t * w.re + t ^ 2 * ‖w‖ ^ 2 / 2) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (β : ℂ), β ≠ 0 →
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ (d - 1)) = (1 - (1 - β) ^ d) / ((d : ℂ) * β)) := by
  constructor
  · intro t w hne
    have hpos : 0 < ‖1 - (t : ℂ) * w‖ := norm_pos_iff.mpr hne
    have hlog_sq : 2 * Real.log ‖1 - (t : ℂ) * w‖ = Real.log (‖1 - (t : ℂ) * w‖ ^ 2) := by
      rw [Real.log_pow]
      ring
    have hle_sub : Real.log (‖1 - (t : ℂ) * w‖ ^ 2) ≤ ‖1 - (t : ℂ) * w‖ ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (pow_pos hpos 2)
    have hexpand : ‖1 - (t : ℂ) * w‖ ^ 2 - 1 = -2 * t * w.re + t ^ 2 * ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    linarith
  · intro d hd β hβ
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set F : ℝ → ℂ := fun t => -((1 - (t : ℂ) * β) ^ d) / ((d : ℂ) * β)
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - (t : ℂ) * β) ^ (d - 1)) t := by
      intro t _
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hconst : ∀ y : ℝ, y ≠ t → slope (fun x : ℝ => (x : ℂ)) t y = (1 : ℂ) := by
          intro y hy
          rw [slope_def_module, Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (sub_ne_zero.mpr hy), Complex.ofReal_one]
        exact tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun y hy => (hconst y hy).symm)
      have hlin : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * β) (-β) t := by
        have hm : HasDerivAt (fun x : ℝ => (x : ℂ) * β) β t := by
          simpa [one_mul] using hof.mul_const β
        exact HasDerivAt.const_sub (1 : ℂ) hm
      have hpow : HasDerivAt (fun x : ℝ => (1 - (x : ℂ) * β) ^ d)
          ((d : ℂ) * (1 - (t : ℂ) * β) ^ (d - 1) * (-β)) t :=
        hlin.pow d
      have hneg := hpow.neg
      have hdiv := hneg.div_const ((d : ℂ) * β)
      convert hdiv using 1
      field_simp [hdC, hβ]
    have hcont : Continuous (fun t : ℝ => (1 - (t : ℂ) * β) ^ (d - 1)) := by
      fun_prop
    have hint : IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) * β) ^ (d - 1))
        MeasureTheory.volume 0 1 := hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp [F]
    simp only [one_mul, zero_mul, sub_zero, one_pow]
    ring

end DualSmale.Proofs
end
end
