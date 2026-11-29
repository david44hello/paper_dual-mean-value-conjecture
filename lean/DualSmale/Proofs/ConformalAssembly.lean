/-
DualSmale — Proposition 2.4 height assembly and Section 2 conformal-height assembly
for Proposition 2.4 and Theorem 1.3.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Defs.RatPos
public import DualSmale.Defs.BackgroundFacts
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.RationalPositivity
public import DualSmale.Proofs.LinearAssembly

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

private lemma multiset_map_sum_le {α : Type*} (M : Multiset α)
    (f g : α → ℝ) (hle : ∀ a ∈ M, f a ≤ g a) :
    (M.map f).sum ≤ (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M' ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : f a ≤ g a := hle a (Multiset.mem_cons_self a M')
    have hrest : (M'.map f).sum ≤ (M'.map g).sum :=
      ih (fun b hb => hle b (Multiset.mem_cons_of_mem hb))
    linarith

private lemma multiset_map_sum_le_of_le {α : Type*} {M N : Multiset α}
    (hMN : M ≤ N) (f : α → ℝ) (hf : ∀ a ∈ N, 0 ≤ f a) :
    (M.map f).sum ≤ (N.map f).sum := by
  rcases Multiset.le_iff_exists_add.mp hMN with ⟨K, rfl⟩
  rw [Multiset.map_add, Multiset.sum_add]
  have hK : 0 ≤ (K.map f).sum := by
    apply Multiset.sum_nonneg
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨a, ha, rfl⟩
    exact hf a (Multiset.mem_add.mpr (Or.inr ha))
  linarith

private lemma multiset_map_sum_lt_of_le_of_exists_lt {α : Type*} (M : Multiset α)
    (f g : α → ℝ) (hle : ∀ a ∈ M, f a ≤ g a) (hlt : ∃ a ∈ M, f a < g a) :
    (M.map f).sum < (M.map g).sum := by
  rcases hlt with ⟨a₀, ha₀, hlt₀⟩
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ha₀
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have hrest : (M'.map f).sum ≤ (M'.map g).sum :=
    multiset_map_sum_le M' f g (fun b hb => hle b (Multiset.mem_cons_of_mem hb))
  linarith

private lemma list_ofFn_map_sum {m : ℕ} {α : Type*} (pts : Fin m → α) (f : α → ℝ) :
    ((((List.ofFn pts : List α) : Multiset α).map f).sum) = ∑ j : Fin m, f (pts j) := by
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn]
  exact List.sum_ofFn (f := fun j : Fin m => f (pts j))

/-- Proposition 2.4 (`prop:local-mass`) algebraic & height-sum assembly. -/
theorem prop_2_4_local_mass_of_kernel_and_height (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (_hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x : ℂ → ℝ)
    (hx_nonneg : ∀ c ∈ localMassDomain P v c₁ δ, 0 ≤ x c)
    (hkernel :
      let s := (1 + δ) / 2
      ∀ c ∈ criticalCopies P, c ∈ localMassDomain P v c₁ δ →
        (2 * x c / (d : ℝ)) * (‖P.eval c‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval c / c‖ ^ 2)
    (hx_sum :
      let s := (1 + δ) / 2
      s * δ / (3 * (4 - δ)) ≤
        (((criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ)).map x).sum) :
    4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ := by
  set s : ℝ := (1 + δ) / 2
  set S : Multiset ℂ := (criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have h4mδ : 0 < 4 - δ := by linarith
  have hsum_pos : 0 < (S.map x).sum := by
    have hlow : 0 < s * δ / (3 * (4 - δ)) := by positivity
    linarith [hx_sum]
  have hex_pos : ∃ c ∈ S, 0 < x c := by
    by_contra hall
    push Not at hall
    have hle0 : (S.map x).sum ≤ 0 := by
      have hzero : (S.map (fun _ => (0 : ℝ))).sum = 0 := by simp
      rw [← hzero]
      exact multiset_map_sum_le S x (fun _ => 0) hall
    linarith
  have hPc_gt : ∀ c ∈ S, (1 - δ) * ‖v‖ < ‖P.eval c‖ := by
    intro c hc
    have hc_dom : c ∈ localMassDomain P v c₁ δ := (Multiset.mem_filter.mp hc).2
    have hc_ball : ‖P.eval c - v‖ < δ * ‖v‖ :=
      connectedComponentIn_subset {z : ℂ | ‖P.eval z - v‖ < δ * ‖v‖} c₁ hc_dom
    have htri : ‖v‖ - ‖P.eval c‖ ≤ ‖P.eval c - v‖ := by
      have h1 := norm_sub_norm_le v (P.eval c)
      simpa [norm_sub_rev] using h1
    nlinarith
  have hsq_gt : ∀ c ∈ S, ((1 - δ) / s) ^ 2 < (‖P.eval c‖ / (s * ‖v‖)) ^ 2 := by
    intro c hc
    have h1 : (1 - δ) / s < ‖P.eval c‖ / (s * ‖v‖) := by
      have hlt := hPc_gt c hc
      have hsv : 0 < s * ‖v‖ := mul_pos hs_pos hv
      rw [div_lt_div_iff₀ hs_pos hsv]
      nlinarith
    have h0 : 0 ≤ (1 - δ) / s := by positivity
    nlinarith
  have hle_each : ∀ c ∈ S,
      (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c ≤ ‖P.eval c / c‖ ^ 2 := by
    intro c hc
    have hc_mem := Multiset.mem_filter.mp hc
    have hxc : 0 ≤ x c := hx_nonneg c hc_mem.2
    have hsq : ((1 - δ) / s) ^ 2 ≤ (‖P.eval c‖ / (s * ‖v‖)) ^ 2 := le_of_lt (hsq_gt c hc)
    have hk := hkernel c hc_mem.1 hc_mem.2
    have hstep : (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c ≤
        (2 * x c / (d : ℝ)) * (‖P.eval c‖ / (s * ‖v‖)) ^ 2 := by
      have hcoef : 0 ≤ 2 * x c / (d : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hcoef
      linarith [show (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c =
          (2 * x c / (d : ℝ)) * ((1 - δ) / s) ^ 2 by ring]
    exact le_trans hstep hk
  have hlt_ex : ∃ c ∈ S,
      (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c < ‖P.eval c / c‖ ^ 2 := by
    rcases hex_pos with ⟨c, hc, hxc⟩
    refine ⟨c, hc, ?_⟩
    have hc_mem := Multiset.mem_filter.mp hc
    have hsq := hsq_gt c hc
    have hk := hkernel c hc_mem.1 hc_mem.2
    have hcoef : 0 < 2 * x c / (d : ℝ) := by positivity
    have hmul := mul_lt_mul_of_pos_left hsq hcoef
    have heq : (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c =
        (2 * x c / (d : ℝ)) * ((1 - δ) / s) ^ 2 := by ring
    linarith
  have hsum_lt := multiset_map_sum_lt_of_le_of_exists_lt S
    (fun c => (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c)
    (fun c => ‖P.eval c / c‖ ^ 2) hle_each hlt_ex
  have hfactor :
      (S.map (fun c => (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * x c)).sum =
        (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * (S.map x).sum := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a M ih => simp [ih, mul_add]
  rw [hfactor] at hsum_lt
  have hcoef_pos : 0 < 2 * ((1 - δ) / s) ^ 2 / (d : ℝ) := by positivity
  have hchain : (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * (s * δ / (3 * (4 - δ))) ≤
      (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * (S.map x).sum :=
    mul_le_mul_of_nonneg_left hx_sum (le_of_lt hcoef_pos)
  have halg : 4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) =
      (2 * ((1 - δ) / s) ^ 2 / (d : ℝ)) * (s * δ / (3 * (4 - δ))) := by
    have h1pδ : 1 + δ ≠ 0 := by linarith
    have h4mδ_ne : 4 - δ ≠ 0 := ne_of_gt h4mδ
    dsimp [s]
    field_simp [hd_ne, h1pδ, h4mδ_ne]
    ring
  rw [halg]
  exact lt_of_le_of_lt hchain hsum_lt

/-- Proposition 2.4 (`prop:local-mass`) given `Section2ConformalHeightFact`. -/
theorem prop_2_4_local_mass_given_conformal
    (hConf : DualSmale.Background.Section2ConformalHeightFact)
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ)
    (hinv : IsFirstInverseBranch P f ρ)
    (hsing : IsFirstSingularTarget P f ρ v c₁) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ) ∧
    1 / (25 * (d : ℝ)) < localMassSum P v c₁ (1 / 4) := by
  have hv : 0 < ‖v‖ := by rw [hsing.1]; exact hinv.1
  have hgen : ∀ δ : ℝ, 0 < δ → δ < 1 →
      4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ := by
    intro δ hδ0 hδ1
    obtain ⟨m, pts, X, u, x, hpts, hXpos, hXlow, hxpos, hunonneg, hsp, hprod, hkern⟩ :=
      (hConf.2 d hd P hP f ρ v c₁ hinv hsing).1 δ hδ0 hδ1
    have hx_pts_pos : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 < x (pts j) := by
      intro j _
      have hmem : pts j ∈ ((List.ofFn pts : List ℂ) : Multiset ℂ) := by
        simp [List.mem_ofFn]
      rw [hpts] at hmem
      exact hxpos (pts j) (Multiset.mem_filter.mp hmem).2
    have hhs := height_sum_of_blaschke_product Finset.univ u (fun j => x (pts j)) X (1 / 4)
      hXpos (by norm_num) (by norm_num) hx_pts_pos (fun j _ => hunonneg j) (fun j _ => hsp j) hprod
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hhs
    have hX3 : ((1 + δ) / 2) * δ / (3 * (4 - δ)) ≤ X * ((1 - 1 / 2) / (1 + 1 / 2)) := by
      have hdiv3 : ((1 + δ) / 2) * δ / (4 - δ) / 3 ≤ X / 3 :=
        div_le_div_of_nonneg_right hXlow (by norm_num)
      have hleft : ((1 + δ) / 2) * δ / (3 * (4 - δ)) = ((1 + δ) / 2) * δ / (4 - δ) / 3 := by
        have h4mδ : 4 - δ ≠ 0 := by linarith
        field_simp [h4mδ]
      have hright : X * ((1 - 1 / 2) / (1 + 1 / 2)) = X / 3 := by ring
      linarith
    have hsum_eq :
        (((criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ)).map x).sum =
          ∑ j : Fin m, x (pts j) := by
      rw [← hpts]
      exact list_ofFn_map_sum pts x
    have hx_sum :
        ((1 + δ) / 2) * δ / (3 * (4 - δ)) ≤
          (((criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ)).map x).sum := by
      rw [hsum_eq]
      exact le_trans hX3 hhs
    exact prop_2_4_local_mass_of_kernel_and_height d hd P hP v c₁ hv δ hδ0 hδ1 x
      (fun c hc => le_of_lt (hxpos c hc)) hkern hx_sum
  refine ⟨hgen, ?_⟩
  have hq := hgen (1 / 4) (by norm_num) (by norm_num)
  rwa [prop_2_4_quarter_constant d] at hq

/-- Theorem 1.3 (`thm:linear`) given `Section2ConformalHeightFact`. -/
theorem thm_1_3_linear_bound_given_conformal
    (hConf : DualSmale.Background.Section2ConformalHeightFact)
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    2 / (5 * (d : ℝ)) < dualSmaleD P a := by
  obtain ⟨hQnorm, hDeq⟩ := affine_invariance d hd P hdeg a ha
  set Q : ℂ[X] := normalizePoly P a
  rw [hDeq]
  obtain ⟨f, ρ, v, c₁, hinv, hsing⟩ := hConf.1 d hd Q hQnorm
  have hv : 0 < ‖v‖ := by rw [hsing.1]; exact hinv.1
  have hM : ∀ h : ℝ, 0 < h → h < 1 → 12 / 25 * (1 - h) < layerMassM Q v c₁ h := by
    intro h hh0 hh1
    set r : ℝ := Real.sqrt h
    have hr0 : 0 < r := Real.sqrt_pos.mpr hh0
    have hr1 : r < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (le_of_lt hh0) hh1
    have hr2 : r ^ 2 = h := Real.sq_sqrt (le_of_lt hh0)
    obtain ⟨m, pts, X, u, x, hpts, hXpos, hXlow, hxpos, hunonneg, hsp, hprod, hkern⟩ :=
      (hConf.2 d hd Q hQnorm f ρ v c₁ hinv hsing).2 h hh0 hh1
    obtain ⟨hσ0, hσ1, _hH1, hrat⟩ := lemma_2_5_rat_pos r hr0 hr1
    obtain ⟨_hJ1, _hJ2, hJH⟩ := thm_1_3_comparisonJ_identities r hr0 hr1
    have hhs := height_sum_of_blaschke_product Finset.univ u (fun j => x (pts j)) X (ratPosSigma r)
      hXpos hσ0 hσ1 (fun j _ => hxpos j) (fun j _ => hunonneg j) (fun j _ => hsp j) hprod
    have hratio_pos : 0 < (1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r)) := by
      have hs1 : Real.sqrt (ratPosSigma r) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (le_of_lt hσ0) hσ1
      have hs0 : 0 ≤ Real.sqrt (ratPosSigma r) := Real.sqrt_nonneg _
      exact div_pos (by linarith) (by linarith)
    have hJ_le_sum :
        comparisonJReal (ratPosLowerT r) (ratPosW r) *
          ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) ≤
        ∑ j : Fin m, x (pts j) :=
      le_trans (mul_le_mul_of_nonneg_right hXlow (le_of_lt hratio_pos)) hhs
    have hs_pos : 0 < ratPosS r := by
      dsimp [ratPosS, ratPosA]
      nlinarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hsum_kern :
        (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) ≤
          (d : ℝ) * ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hk := hkern j
      have h1 := mul_le_mul_of_nonneg_left hk (le_of_lt hd_pos)
      have hsimp : (d : ℝ) * (2 * x (pts j) / ((d : ℝ) * ratPosS r ^ 2)) =
          (2 / ratPosS r ^ 2) * x (pts j) := by
        field_simp [hd_ne, ne_of_gt hs_pos]
      linarith
    have hsub_sum :
        ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) ≤
          (((criticalCopies Q).filter (fun c => c ∈ layerDomain Q v c₁ h)).map
            (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum := by
      rw [← list_ofFn_map_sum pts (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)]
      exact multiset_map_sum_le_of_le hpts (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)
        (fun c _ => by positivity)
    have hM_ge :
        (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) ≤ layerMassM Q v c₁ h := by
      dsimp [layerMassM]
      rw [hQnorm.1]
      exact le_trans hsum_kern (mul_le_mul_of_nonneg_left hsub_sum (le_of_lt hd_pos))
    have h1mh : 0 < 1 - h := by linarith
    have h2J_eq :
        2 / ratPosS r ^ 2 * comparisonJReal (ratPosLowerT r) (ratPosW r) =
          ratPosH r * (1 - h) := by
      have hJH' : 2 * comparisonJReal (ratPosLowerT r) (ratPosW r) /
          (ratPosS r ^ 2 * (1 - h)) = ratPosH r := by
        simpa [hr2] using hJH
      have hmul := congrArg (fun z => z * (1 - h)) hJH'
      rw [← hmul]
      field_simp [ne_of_gt hs_pos, ne_of_gt h1mh]
    have hstep1 :
        12 / 25 * (1 - h) <
          ratPosH r * (1 - h) * ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) := by
      have hmul := mul_lt_mul_of_pos_right hrat h1mh
      linarith
    have hstep2 :
        ratPosH r * (1 - h) * ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) ≤
          (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) := by
      rw [← h2J_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hJ_le_sum (by positivity)
    exact lt_of_lt_of_le hstep1 (le_trans hstep2 hM_ge)
  exact (thm_1_3_layer_cake_assembly d hd Q hQnorm v c₁ hv hM).2

end DualSmale.Proofs
end
end
