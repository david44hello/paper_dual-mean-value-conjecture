/-
DualSmale — explicit rational positivity lemma and comparison-domain algebraic identities.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.RatPos
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale

/-! ### Exact degree-17 Möbius-transformed polynomial -/

private def ratPosPoly17 (y : ℝ) : ℝ :=
  7372800 +
  137625600 * y +
  1120735232 * y ^ 2 +
  5311864832 * y ^ 3 +
  16340546048 * y ^ 4 +
  34169743360 * y ^ 5 +
  48985449152 * y ^ 6 +
  46608536192 * y ^ 7 +
  26046649808 * y ^ 8 +
  4353192768 * y ^ 9 -
  3506415528 * y ^ 10 -
  623233648 * y ^ 11 +
  2320073300 * y ^ 12 +
  1944574760 * y ^ 13 +
  713222245 * y ^ 14 +
  138205862 * y ^ 15 +
  13259420 * y ^ 16 +
  441800 * y ^ 17

private lemma ratPosPoly17_pos {y : ℝ} (hy : 0 < y) : 0 < ratPosPoly17 y := by
  unfold ratPosPoly17
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have hy3 : 0 ≤ y ^ 3 := by positivity
  have hy4 : 0 ≤ y ^ 4 := by positivity
  have hy5 : 0 ≤ y ^ 5 := by positivity
  have hy6 : 0 ≤ y ^ 6 := by positivity
  have hy7 : 0 ≤ y ^ 7 := by positivity
  have hy8 : 0 ≤ y ^ 8 := by positivity
  have hy9 : 0 < y ^ 9 := by positivity
  have hy12 : 0 ≤ y ^ 12 := by positivity
  have hy13 : 0 ≤ y ^ 13 := by positivity
  have hy14 : 0 ≤ y ^ 14 := by positivity
  have hy15 : 0 ≤ y ^ 15 := by positivity
  have hy16 : 0 ≤ y ^ 16 := by positivity
  have hy17 : 0 ≤ y ^ 17 := by positivity
  by_cases h1 : y ≤ 1
  · have h10 : y ^ 10 ≤ y ^ 9 := by
      have : y ^ 10 = y ^ 9 * y := by ring
      rw [this]
      nlinarith
    have h11 : y ^ 11 ≤ y ^ 9 := by
      have : y ^ 11 = y ^ 10 * y := by ring
      rw [this]
      nlinarith
    have hdom :
        0 < 4353192768 * y ^ 9 - 3506415528 * y ^ 10 - 623233648 * y ^ 11 := by
      nlinarith
    linarith
  · push Not at h1
    have hy10 : 0 < y ^ 10 := by positivity
    have hy11 : 0 < y ^ 11 := by positivity
    have h10_11 : y ^ 10 ≤ y ^ 11 := by
      have : y ^ 11 = y ^ 10 * y := by ring
      rw [this]
      nlinarith
    have h11_12 : y ^ 11 ≤ y ^ 12 := by
      have : y ^ 12 = y ^ 11 * y := by ring
      rw [this]
      nlinarith
    have h12_13 : y ^ 12 ≤ y ^ 13 := by
      have : y ^ 13 = y ^ 12 * y := by ring
      rw [this]
      nlinarith
    have hdom :
        0 < -3506415528 * y ^ 10 - 623233648 * y ^ 11 +
          2320073300 * y ^ 12 + 1944574760 * y ^ 13 := by
      nlinarith
    linarith

private lemma ratPos_poly_factorization (y : ℝ) :
    let u : ℝ := 1 + y
    let A : ℝ := 8 * u ^ 2 - 3 * y ^ 2
    let nh : ℝ := 16 * (3 * A * (u + y) - 16 * y * u ^ 2)
    let dh : ℝ := A * y * (u + y) * (3 * A - 4 * y * u)
    let b : ℝ := (A - 4 * y ^ 2) ^ 2 * u ^ 3
    let e : ℝ := (A - 4 * u ^ 2) * (A - 4 * y * u) * y ^ 3
    let ns : ℝ := A * (b + e)
    let ds : ℝ := (A * (u + y) - 8 * y * u ^ 2) * (b - e)
    (25 * nh * u ^ 3 - 12 * dh) ^ 2 * ds - ns * (25 * nh * u ^ 3 + 12 * dh) ^ 2 =
      32 * y * A * u * ratPosPoly17 y := by
  dsimp only [ratPosPoly17]
  ring

private lemma ratPosH_cleared {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let A := ratPosA x
    ratPosH x = (16 * (3 * A * (1 + x) - 16 * x)) / (A * x * (1 + x) * (3 * A - 4 * x)) := by
  dsimp only
  have hA : 5 < ratPosA x := by unfold ratPosA; nlinarith
  have h3A : 0 < 3 * ratPosA x - 4 * x := by linarith
  have hw3 : ratPosW x + 1 / 3 = (3 * ratPosA x - 4 * x) / (24 * x) := by
    unfold ratPosW ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hfrac : 1 + ratPosLowerT x / (ratPosW x + 1 / 3) =
      (3 * ratPosA x * (1 + x) - 16 * x) / (3 * ratPosA x - 4 * x) := by
    rw [hw3]
    unfold ratPosLowerT ratPosS
    have hxne : x ≠ 0 := ne_of_gt hx0
    have h3ne : 3 * ratPosA x - 4 * x ≠ 0 := ne_of_gt h3A
    rw [div_div_eq_mul_div, one_add_div h3ne]
    congr 1
    field_simp [hxne]
    ring
  unfold ratPosH
  rw [hfrac]
  unfold ratPosS
  field_simp [ne_of_gt hx0, ne_of_gt hA, ne_of_gt h3A, (by linarith : 1 + x ≠ 0)]
  ring

private lemma ratPosSigma_cleared {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let A := ratPosA x
    let b := (A - 4 * x ^ 2) ^ 2
    let e := (A - 4) * (A - 4 * x) * x ^ 3
    ratPosSigma x = (A * (1 - x) * (b + e)) / ((A * (1 + x) - 8 * x) * (b - e)) := by
  dsimp only
  have hA : 5 < ratPosA x := by unfold ratPosA; nlinarith
  have hA8 : ratPosA x < 8 := by unfold ratPosA; nlinarith
  have hwt_pos : 0 < ratPosW x + ratPosLowerT x := by
    unfold ratPosW ratPosLowerT ratPosS
    have : 0 < ratPosA x / 8 / x - 1 / 2 + (ratPosA x / 8 - 1 / 2) := by
      have h1 : 5 / 8 < ratPosA x / 8 / x := by
        rw [lt_div_iff₀ hx0]
        nlinarith
      linarith
    exact this
  have hwt1 : ratPosW x - ratPosLowerT x = ratPosA x * (1 - x) / (8 * x) := by
    unfold ratPosW ratPosLowerT ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hwt2 : ratPosW x + ratPosLowerT x = (ratPosA x * (1 + x) - 8 * x) / (8 * x) := by
    unfold ratPosW ratPosLowerT ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hfac1 : (ratPosW x - ratPosLowerT x) / (ratPosW x + ratPosLowerT x) =
      (ratPosA x * (1 - x)) / (ratPosA x * (1 + x) - 8 * x) := by
    rw [hwt1, hwt2]
    have hden : ratPosA x * (1 + x) - 8 * x ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hwt2
      linarith
    field_simp [ne_of_gt hx0, hden]
  have hT2 : ratPosUpperT x ^ 2 = (ratPosA x - 4 * x ^ 2) ^ 2 / (64 * x ^ 4) := by
    unfold ratPosUpperT ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have htw : ratPosLowerT x * ratPosW x =
      ((ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3) / (64 * x ^ 4) := by
    unfold ratPosLowerT ratPosW ratPosS
    field_simp [ne_of_gt hx0]
    ring
  have hT2_gt_tw : ratPosLowerT x * ratPosW x < ratPosUpperT x ^ 2 := by
    have ht_pos : 0 < ratPosLowerT x := by unfold ratPosLowerT ratPosS; linarith
    have hw_gt_t : ratPosLowerT x < ratPosW x := by
      have : 0 < ratPosW x - ratPosLowerT x := by rw [hwt1]; exact div_pos (by nlinarith) (by positivity)
      linarith
    have hT_gt_w : ratPosW x < ratPosUpperT x := by
      unfold ratPosW ratPosUpperT ratPosS
      have : ratPosA x / 8 / x < ratPosA x / 8 / x ^ 2 := by
        rw [div_lt_div_iff₀ hx0 (by positivity)]
        have hx2x : x ^ 2 < x := by nlinarith
        nlinarith
      linarith
    nlinarith
  have hbe_ne : (ratPosA x - 4 * x ^ 2) ^ 2 - (ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3 ≠ 0 := by
    intro h0
    have hsub : ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x = 0 := by
      rw [hT2, htw, ← sub_div, h0, zero_div]
    linarith
  have hfac2 :
      (ratPosUpperT x ^ 2 + ratPosLowerT x * ratPosW x) /
        (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x) =
      ((ratPosA x - 4 * x ^ 2) ^ 2 + (ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3) /
        ((ratPosA x - 4 * x ^ 2) ^ 2 - (ratPosA x - 4) * (ratPosA x - 4 * x) * x ^ 3) := by
    rw [hT2, htw, ← add_div, ← sub_div]
    field_simp [ne_of_gt hx0, hbe_ne]
  unfold ratPosSigma
  rw [hfac1, hfac2, div_mul_div_comm]

/-- Lemma 2.5 (`lem:rat-pos`): explicit rational positivity on `(0, 1)`. -/
theorem lemma_2_5_rat_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ratPosSigma x ∧
    ratPosSigma x < 1 ∧
    1 < ratPosH x ∧
    12 / 25 < ratPosH x * ((1 - Real.sqrt (ratPosSigma x)) / (1 + Real.sqrt (ratPosSigma x))) := by
  have hx2_pos : 0 < x ^ 2 := by positivity
  have hx2_lt_x : x ^ 2 < x := by nlinarith
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith
  have hA_gt5 : 5 < ratPosA x := by
    unfold ratPosA
    nlinarith
  have hA_lt8 : ratPosA x < 8 := by
    unfold ratPosA
    nlinarith
  have hs_pos : 0 < ratPosS x := by
    unfold ratPosS
    linarith
  have hs_lt1 : ratPosS x < 1 := by
    unfold ratPosS
    linarith
  have ht_pos : 0 < ratPosLowerT x := by
    unfold ratPosLowerT ratPosS
    linarith
  have hwt : ratPosLowerT x < ratPosW x := by
    unfold ratPosLowerT ratPosW
    have : ratPosS x < ratPosS x / x := by
      rw [lt_div_iff₀ hx0]
      nlinarith
    linarith
  have hwT : ratPosW x < ratPosUpperT x := by
    unfold ratPosW ratPosUpperT
    have hdiv : ratPosS x / x < ratPosS x / x ^ 2 := by
      rw [div_lt_div_iff₀ hx0 hx2_pos]
      nlinarith
    linarith
  have hw_pos : 0 < ratPosW x := lt_trans ht_pos hwt
  have hT_pos : 0 < ratPosUpperT x := lt_trans hw_pos hwT
  have hT2_gt_tw : ratPosLowerT x * ratPosW x < ratPosUpperT x ^ 2 := by nlinarith
  have hT2_gt_w2 : ratPosW x ^ 2 < ratPosUpperT x ^ 2 := by nlinarith
  have hwt_pos : 0 < ratPosW x + ratPosLowerT x := by linarith
  have hT2_sub_pos : 0 < ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x := by linarith
  have hσ_pos : 0 < ratPosSigma x := by
    unfold ratPosSigma
    have h1 : 0 < (ratPosW x - ratPosLowerT x) / (ratPosW x + ratPosLowerT x) :=
      div_pos (by linarith) hwt_pos
    have h2 : 0 < (ratPosUpperT x ^ 2 + ratPosLowerT x * ratPosW x) /
        (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x) :=
      div_pos (by nlinarith) hT2_sub_pos
    exact mul_pos h1 h2
  have hσ_lt1 : ratPosSigma x < 1 := by
    have h1 : ratPosW x + ratPosLowerT x ≠ 0 := ne_of_gt hwt_pos
    have h2 : ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x ≠ 0 := ne_of_gt hT2_sub_pos
    have hdiff :
        1 - ratPosSigma x =
          2 * ratPosLowerT x * (ratPosUpperT x ^ 2 - ratPosW x ^ 2) /
            ((ratPosW x + ratPosLowerT x) *
              (ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x)) := by
      unfold ratPosSigma
      rw [div_mul_div_comm, one_sub_div (mul_ne_zero h1 h2)]
      congr 1
      ring
    have hpos : 0 < 1 - ratPosSigma x := by
      rw [hdiff]
      exact div_pos (by nlinarith) (mul_pos hwt_pos hT2_sub_pos)
    linarith
  have hH_gt1 : 1 < ratPosH x := by
    unfold ratPosH
    have hden_pos : 0 < ratPosS x * x * (1 + x) := by positivity
    have hden_lt2 : ratPosS x * x * (1 + x) < 2 := by nlinarith
    have hfac1 : 1 < 2 / (ratPosS x * x * (1 + x)) := by
      rw [one_lt_div hden_pos]
      exact hden_lt2
    have hfac2 : 1 < 1 + ratPosLowerT x / (ratPosW x + 1 / 3) := by
      have : 0 < ratPosLowerT x / (ratPosW x + 1 / 3) := div_pos ht_pos (by linarith)
      linarith
    nlinarith
  -- Möbius substitution x = y / (1 + y)
  set y : ℝ := x / (1 - x)
  have h1mx : 0 < 1 - x := by linarith
  have hy : 0 < y := div_pos hx0 h1mx
  set u : ℝ := 1 + y
  have hu : 0 < u := by linarith
  have hx_eq : x = y / u := by
    dsimp [u, y]
    field_simp [ne_of_gt h1mx]
    ring
  set Ay : ℝ := 8 * u ^ 2 - 3 * y ^ 2
  set nhy : ℝ := 16 * (3 * Ay * (u + y) - 16 * y * u ^ 2)
  set dhy : ℝ := Ay * y * (u + y) * (3 * Ay - 4 * y * u)
  set by_ : ℝ := (Ay - 4 * y ^ 2) ^ 2 * u ^ 3
  set ey : ℝ := (Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3
  set nsy : ℝ := Ay * (by_ + ey)
  set dsy : ℝ := (Ay * (u + y) - 8 * y * u ^ 2) * (by_ - ey)
  have hA_sub : ratPosA x = Ay / u ^ 2 := by
    unfold ratPosA
    rw [hx_eq]
    dsimp [Ay]
    field_simp [ne_of_gt hu]
  have hAy_pos : 0 < Ay := by
    dsimp [Ay, u]
    nlinarith
  have h3Ay_pos : 0 < 3 * Ay - 4 * y * u := by
    dsimp [Ay, u]
    nlinarith
  have hdhy_pos : 0 < dhy := by
    dsimp [dhy]
    positivity
  have hfac_ds1 : 0 < Ay * (u + y) - 8 * y * u ^ 2 := by
    dsimp [Ay, u]
    nlinarith
  have hbe_pos : 0 < by_ - ey := by
    have hrel :
        (by_ - ey) / (64 * y ^ 4 * u ^ 3) = ratPosUpperT x ^ 2 - ratPosLowerT x * ratPosW x := by
      unfold ratPosUpperT ratPosLowerT ratPosW ratPosS
      rw [hA_sub, hx_eq]
      dsimp [by_, ey]
      field_simp [ne_of_gt hy, ne_of_gt hu]
      ring
    have hdiv_pos : 0 < (by_ - ey) / (64 * y ^ 4 * u ^ 3) := by
      rw [hrel]
      exact hT2_sub_pos
    have hden_pos : 0 < 64 * y ^ 4 * u ^ 3 := by positivity
    exact (div_pos_iff_of_pos_right hden_pos).mp hdiv_pos
  have hdsy_pos : 0 < dsy := mul_pos hfac_ds1 hbe_pos
  have hH_eq : ratPosH x = (nhy * u ^ 3) / dhy := by
    rw [ratPosH_cleared hx0 hx1]
    rw [hA_sub, hx_eq]
    dsimp only [nhy, dhy]
    have h1 : 1 + y / u = (u + y) / u := by field_simp [ne_of_gt hu]
    have h2 : 3 * (Ay / u ^ 2) - 4 * (y / u) = (3 * Ay - 4 * y * u) / u ^ 2 := by
      field_simp [ne_of_gt hu]
    rw [h1, h2]
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have hAy_ne : Ay ≠ 0 := ne_of_gt hAy_pos
    have h3Ay_ne : 3 * Ay - 4 * y * u ≠ 0 := ne_of_gt h3Ay_pos
    have huy_ne : u + y ≠ 0 := by positivity
    field_simp [hu_ne, hy_ne, hAy_ne, h3Ay_ne, huy_ne]
  have hσ_eq : ratPosSigma x = nsy / dsy := by
    rw [ratPosSigma_cleared hx0 hx1]
    rw [hA_sub, hx_eq]
    dsimp only [nsy, dsy, by_, ey]
    have h1mx_u : 1 - y / u = 1 / u := by
      dsimp only [u]
      field_simp [ne_of_gt hu]
      ring
    have h1px_u : 1 + y / u = (u + y) / u := by
      field_simp [ne_of_gt hu]
    have hb_u : (Ay / u ^ 2 - 4 * (y / u) ^ 2) ^ 2 = (Ay - 4 * y ^ 2) ^ 2 / u ^ 4 := by
      field_simp [ne_of_gt hu]
    have he_u :
        (Ay / u ^ 2 - 4) * (Ay / u ^ 2 - 4 * (y / u)) * (y / u) ^ 3 =
          ((Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3) / u ^ 7 := by
      field_simp [ne_of_gt hu]
    have hnum_u :
        (Ay / u ^ 2 - 4 * (y / u) ^ 2) ^ 2 +
          (Ay / u ^ 2 - 4) * (Ay / u ^ 2 - 4 * (y / u)) * (y / u) ^ 3 =
        ((Ay - 4 * y ^ 2) ^ 2 * u ^ 3 + (Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3) / u ^ 7 := by
      rw [hb_u, he_u]
      field_simp [ne_of_gt hu]
    have hden_u :
        (Ay / u ^ 2 - 4 * (y / u) ^ 2) ^ 2 -
          (Ay / u ^ 2 - 4) * (Ay / u ^ 2 - 4 * (y / u)) * (y / u) ^ 3 =
        ((Ay - 4 * y ^ 2) ^ 2 * u ^ 3 - (Ay - 4 * u ^ 2) * (Ay - 4 * y * u) * y ^ 3) / u ^ 7 := by
      rw [hb_u, he_u]
      field_simp [ne_of_gt hu]
    have hlin_u :
        Ay / u ^ 2 * (1 + y / u) - 8 * (y / u) = (Ay * (u + y) - 8 * y * u ^ 2) / u ^ 3 := by
      rw [h1px_u]
      field_simp [ne_of_gt hu]
    rw [h1mx_u, hnum_u, hden_u, hlin_u]
    field_simp [ne_of_gt hu, ne_of_gt hfac_ds1, ne_of_gt hbe_pos]
  have hpoly_pos :
      0 < (25 * nhy * u ^ 3 - 12 * dhy) ^ 2 * dsy - nsy * (25 * nhy * u ^ 3 + 12 * dhy) ^ 2 := by
    have hfac := ratPos_poly_factorization y
    dsimp only at hfac
    rw [hfac]
    have hP17 := ratPosPoly17_pos hy
    positivity
  have hsq :
      ratPosSigma x * (ratPosH x + 12 / 25) ^ 2 < (ratPosH x - 12 / 25) ^ 2 := by
    rw [hH_eq, hσ_eq]
    have hdiv :
        0 < ((nhy * u ^ 3 / dhy - 12 / 25) ^ 2 -
          (nsy / dsy) * (nhy * u ^ 3 / dhy + 12 / 25) ^ 2) := by
      have hid :
          (nhy * u ^ 3 / dhy - 12 / 25) ^ 2 -
            (nsy / dsy) * (nhy * u ^ 3 / dhy + 12 / 25) ^ 2 =
            ((25 * nhy * u ^ 3 - 12 * dhy) ^ 2 * dsy -
              nsy * (25 * nhy * u ^ 3 + 12 * dhy) ^ 2) / (625 * dhy ^ 2 * dsy) := by
        field_simp [ne_of_gt hdhy_pos, ne_of_gt hdsy_pos]
        ring
      rw [hid]
      exact div_pos hpoly_pos (by positivity)
    linarith only [hdiv]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (ratPosSigma x) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (ratPosSigma x) ^ 2 = ratPosSigma x :=
    Real.sq_sqrt (le_of_lt hσ_pos)
  have hlin : Real.sqrt (ratPosSigma x) * (ratPosH x + 12 / 25) < ratPosH x - 12 / 25 := by
    have hsq' : (Real.sqrt (ratPosSigma x) * (ratPosH x + 12 / 25)) ^ 2 <
        (ratPosH x - 12 / 25) ^ 2 := by
      rw [mul_pow, hsqrt_sq]
      exact hsq
    nlinarith only [hsq', hsqrt_nonneg, hH_gt1]
  have hmain :
      12 / 25 < ratPosH x * ((1 - Real.sqrt (ratPosSigma x)) / (1 + Real.sqrt (ratPosSigma x))) := by
    have hden : 0 < 1 + Real.sqrt (ratPosSigma x) := by linarith only [hsqrt_nonneg]
    rw [mul_div_assoc', lt_div_iff₀ hden]
    linarith only [hlin]
  exact ⟨hσ_pos, hσ_lt1, hH_gt1, hmain⟩

/-- Algebraic comparison-domain identities inside Proof of Theorem 1.3:
    boundary sign of `J(z)` on `iℝ` and `|z + 1/2| = s`, and `2 J(w) / (s² (1 - h)) = H`. -/
theorem thm_1_3_comparisonJ_identities (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let h := x ^ 2
    let s := ratPosS x
    let t := ratPosLowerT x
    let w := ratPosW x
    (∀ y : ℝ, (comparisonJ t (Complex.I * (y : ℂ))).re < 0) ∧
    (∀ z : ℂ, ‖z + (1 / 2 : ℂ)‖ = s → 0 ≤ z.re → z.re ≤ t →
      ‖z + (1 / 3 : ℂ)‖ ^ 2 * (comparisonJ t z).re =
        (z.re - t) * ((t - z.re) / 3 + 1 / 9) ∧
      (comparisonJ t z).re ≤ 0) ∧
    2 * comparisonJReal t w / (s ^ 2 * (1 - h)) = ratPosH x := by
  dsimp only
  have ht_pos : 0 < ratPosLowerT x := by
    unfold ratPosLowerT ratPosS ratPosA
    nlinarith
  have hs_eq : ratPosS x = ratPosLowerT x + 1 / 2 := by
    unfold ratPosLowerT
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold comparisonJ
    set u : ℂ := Complex.I * (y : ℂ) + (1 / 3 : ℂ)
    have hu_re : u.re = 1 / 3 := by
      simp [u]
    have hu_im : u.im = y := by
      simp [u]
    have hu_nsq : Complex.normSq u = 1 / 9 + y ^ 2 := by
      rw [Complex.normSq_apply, hu_re, hu_im]
      ring
    have hu_nsq_pos : 0 < Complex.normSq u := by
      rw [hu_nsq]
      positivity
    rw [Complex.sub_re, Complex.div_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, zero_div, add_zero, zero_sub]
    rw [hu_re]
    have hpos : 0 < ratPosLowerT x * (ratPosLowerT x + 1 / 3) * (1 / 3) / Complex.normSq u :=
      div_pos (by nlinarith) hu_nsq_pos
    linarith only [hpos]
  · intro z hz hre0 hret
    set t := ratPosLowerT x
    set s := ratPosS x
    set u : ℂ := z + (1 / 3 : ℂ)
    have hu_re : u.re = z.re + 1 / 3 := by simp [u]
    have hu_im : u.im = z.im := by simp [u]
    have hu_nsq_eq : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
    have hu_nsq_pos : 0 < ‖u‖ ^ 2 := by
      rw [← hu_nsq_eq, Complex.normSq_apply, hu_re, hu_im]
      have h1 : 0 < (z.re + 1 / 3) * (z.re + 1 / 3) := by positivity
      have h2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
      linarith only [h1, h2]
    have hhalf_sq : (z.re + 1 / 2) ^ 2 + z.im ^ 2 = (t + 1 / 2) ^ 2 := by
      have h1 : Complex.normSq (z + (1 / 2 : ℂ)) = ‖z + (1 / 2 : ℂ)‖ ^ 2 :=
        Complex.normSq_eq_norm_sq _
      rw [hz, hs_eq] at h1
      rw [Complex.normSq_apply] at h1
      simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, zero_div, add_zero] at h1
      nlinarith only [h1]
    have hu_sq : ‖u‖ ^ 2 = t ^ 2 + t - z.re / 3 + 1 / 9 := by
      rw [← hu_nsq_eq, Complex.normSq_apply, hu_re, hu_im]
      nlinarith only [hhalf_sq]
    have hJre :
        (comparisonJ t z).re = z.re - t * (t + 1 / 3) * (z.re + 1 / 3) / ‖u‖ ^ 2 := by
      unfold comparisonJ
      rw [Complex.sub_re, Complex.div_re, hu_nsq_eq]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      rw [hu_re]
    have hid : ‖u‖ ^ 2 * (comparisonJ t z).re = (z.re - t) * ((t - z.re) / 3 + 1 / 9) := by
      rw [hJre]
      have hne : ‖u‖ ^ 2 ≠ 0 := ne_of_gt hu_nsq_pos
      calc
        ‖u‖ ^ 2 * (z.re - t * (t + 1 / 3) * (z.re + 1 / 3) / ‖u‖ ^ 2)
            = ‖u‖ ^ 2 * z.re - t * (t + 1 / 3) * (z.re + 1 / 3) := by
              rw [mul_sub, mul_div_cancel₀ _ hne]
        _ = (t ^ 2 + t - z.re / 3 + 1 / 9) * z.re - t * (t + 1 / 3) * (z.re + 1 / 3) := by
              rw [hu_sq]
        _ = (z.re - t) * ((t - z.re) / 3 + 1 / 9) := by ring
    refine ⟨hid, ?_⟩
    have hle : ‖u‖ ^ 2 * (comparisonJ t z).re ≤ 0 := by
      rw [hid]
      nlinarith only [hret]
    nlinarith only [hle, hu_nsq_pos]
  · set s := ratPosS x
    set t := ratPosLowerT x
    set w := ratPosW x
    have hs_pos : 0 < s := by
      dsimp only [s, ratPosS, ratPosA]
      nlinarith only [hx0, hx1]
    have hw_pos : 0 < w := by
      dsimp only [w, ratPosW]
      have : s < s / x := by
        rw [lt_div_iff₀ hx0]
        nlinarith only [hs_pos, hx1]
      have ht' : 0 < s - 1 / 2 := ht_pos
      linarith only [this, ht']
    have hw3_ne : w + 1 / 3 ≠ 0 := by linarith only [hw_pos]
    have hJ_fac : comparisonJReal t w = (w - t) * (1 + t / (w + 1 / 3)) := by
      unfold comparisonJReal
      field_simp [hw3_ne]
      ring
    have hwt : w - t = s * (1 - x) / x := by
      dsimp only [w, t, ratPosW, ratPosLowerT]
      field_simp [ne_of_gt hx0]
      ring
    rw [hJ_fac, hwt]
    unfold ratPosH
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hx_ne : x ≠ 0 := ne_of_gt hx0
    have h1mx : 1 - x ≠ 0 := by linarith only [hx1]
    have h1px : 1 + x ≠ 0 := by linarith only [hx0]
    have h1mx2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h1mx2]
    change 2 * (s * (1 - x) / x * (1 + t / (w + 1 / 3))) / (s ^ 2 * ((1 - x) * (1 + x))) =
      2 / (s * x * (1 + x)) * (1 + t / (w + 1 / 3))
    field_simp [hs_ne, hx_ne, h1mx, h1px]

end DualSmale.Proofs
end
end
