module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.ShellGeometry

/-!
# Diagonal Shell Creation Lower Bounds

This module formalizes the $L^2$ orthogonality and diagonal lower bounds for the photon creation
operator restricted to the coordinate shells $F_{N+1, r}$ from Section 7 of Mads J. Damgaard,
*Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 7, Eqs. `\label{F_n_A_n_lower_bound_v1}`, `\label{F_n_A_n_lower_bound_sum}`:
  `memLp_diag_shell`, `diag_shell_norm_sq_ge`, `memLp_diag_sum`, `diag_sum_norm_sq_ge`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12870

theorem lintegral_indicator_inv_norm_eq {S : Set Vec3}
    (hS : MeasurableSet S) (hint : IntegrableOn (fun q : Vec3 ↦ ‖q‖⁻¹) S) :
    (∫⁻ q : Vec3, S.indicator (fun q ↦ ENNReal.ofReal ‖q‖⁻¹) q ∂volume) =
      ENNReal.ofReal (∫ q in S, ‖q‖⁻¹ ∂volume) := by
  rw [lintegral_indicator hS,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]

private theorem lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ a ∈ s, AEMeasurable (f a) μ) :
    (∫⁻ x, ∑ a ∈ s, f a x ∂μ) = ∑ a ∈ s, ∫⁻ x, f a x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    rw [lintegral_add_left' (hf a (Finset.mem_cons_self a s)) _,
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

theorem memLp_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ a ∈ s, MemLp (f a) 2 μ) :
    MemLp (∑ a ∈ s, f a) 2 μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [MemLp.zero]
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

theorem eLpNorm_sum_sq_le_card_mul_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ a ∈ s, MemLp (f a) 2 μ) :
    (eLpNorm (∑ a ∈ s, f a) 2 μ).toReal ^ 2 ≤
      (s.card : ℝ) * ∑ a ∈ s, (eLpNorm (f a) 2 μ).toReal ^ 2 := by
  have hsum_ne : (∑ a ∈ s, eLpNorm (f a) 2 μ) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun a ha ↦ (hf a ha).eLpNorm_lt_top).ne
  have hle : (eLpNorm (∑ a ∈ s, f a) 2 μ).toReal ≤ ∑ a ∈ s, (eLpNorm (f a) 2 μ).toReal :=
    (ENNReal.toReal_mono hsum_ne (eLpNorm_sum_le one_le_two)).trans_eq
      (ENNReal.toReal_sum fun a ha ↦ (hf a ha).eLpNorm_lt_top.ne)
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ))
    (fun a ↦ (eLpNorm (f a) 2 μ).toReal)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

theorem eLpNorm_sub_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (eLpNorm u 2 μ).toReal - (eLpNorm v 2 μ).toReal ≤ (eLpNorm (u + v) 2 μ).toReal := by
  have huv := hu.add hv
  have htri : eLpNorm u 2 μ ≤ eLpNorm (u + v) 2 μ + eLpNorm v 2 μ := by
    conv_lhs => rw [show u = (u + v) + (-v) by ext x; simp]
    simpa [eLpNorm_neg] using eLpNorm_add_le (f := u + v) (g := -v) (μ := μ) one_le_two
  have hne := ENNReal.add_ne_top.mpr ⟨huv.eLpNorm_lt_top.ne, hv.eLpNorm_lt_top.ne⟩
  have hreal := (ENNReal.toReal_mono hne htri).trans_eq
    (ENNReal.toReal_add huv.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne)
  linarith

theorem lintegral_norm_sq_sum_of_ae_disjoint {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a) μ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ᵐ x ∂μ, f a x = 0 ∨ f b x = 0) :
    (∫⁻ x, ENNReal.ofReal (‖(∑ a ∈ s, f a) x‖ ^ 2) ∂μ) =
      ∑ a ∈ s, ∫⁻ x, ENNReal.ofReal (‖f a x‖ ^ 2) ∂μ := by
  classical
  have hm : ∀ a ∈ s, AEMeasurable (fun x ↦ ENNReal.ofReal (‖f a x‖ ^ 2)) μ := fun a ha ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_pow 2).comp_aestronglyMeasurable (hf a ha).norm).aemeasurable
  rw [← lintegral_finset_sum_ae s hm]
  have hall : ∀ᵐ x ∂μ, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a x = 0 ∨ f b x = 0 := by
    rw [eventually_all_finset]; intro a ha; rw [eventually_all_finset]; intro b hb
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hab)
    · exact (hdisj a ha b hb hab).mono fun _ hx _ ↦ hx
  refine lintegral_congr_ae (hall.mono fun x hx ↦ ?_)
  dsimp only; rw [Finset.sum_apply]
  by_cases hne : ∃ a ∈ s, f a x ≠ 0
  · obtain ⟨a₀, ha₀s, hfa₀⟩ := hne
    have h0 : ∀ b ∈ s, b ≠ a₀ → f b x = 0 := fun b hbs hba ↦
      (hx a₀ ha₀s b hbs hba.symm).resolve_left hfa₀
    rw [Finset.sum_eq_single a₀ (fun b hbs hba ↦ h0 b hbs hba) (fun hn ↦ False.elim (hn ha₀s)),
      Finset.sum_eq_single a₀ (fun b hbs hba ↦ by simp [h0 b hbs hba])
        (fun hn ↦ False.elim (hn ha₀s))]
  · push Not at hne
    rw [Finset.sum_eq_zero hne, Finset.sum_eq_zero fun b hbs ↦ by simp [hne b hbs]]; simp

theorem memLp_and_norm_sq_indicator_aPlusTerm_le
    {m : ℕ} (l : Fin (m + 1)) {E : Set (PhotonMomenta (m + 1))} (hE : MeasurableSet E)
    (h : SectorHilbert m) {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ᵐ y : ConfigSpace m ∂volume, h y ≠ 0 →
      ∃ S : Set Vec3, MeasurableSet S ∧ IntegrableOn (fun q : Vec3 ↦ ‖q‖⁻¹) S ∧
        {q : Vec3 | insertCoord l q y.1 ∈ E} ⊆ S ∧ (∫ q in S, ‖q‖⁻¹) ≤ C) :
    MemLp ((E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)) 2 volume ∧
      (eLpNorm ((E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)) 2 volume).toReal ^ 2 ≤
        (m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2 := by
  have hm_fn : AEStronglyMeasurable
      ((E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)) volume :=
    (AEStronglyMeasurable.aPlusTerm l (Lp.aestronglyMeasurable h)).indicator
      (hE.prod MeasurableSet.univ)
  have hle : (∫⁻ x : ConfigSpace (m + 1), ENNReal.ofReal
        (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h) x‖ ^ 2) ∂volume) ≤
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2) := by
    rw [lintegral_norm_sq_indicator_aPlusTerm l hE (Lp.aestronglyMeasurable h)]
    have hbound : ∀ᵐ y : ConfigSpace m ∂volume,
        ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2) *
            (∫⁻ q : Vec3, {q : Vec3 | insertCoord l q y.1 ∈ E}.indicator
              (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q ∂volume) ≤
          ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) * ENNReal.ofReal (‖h y‖ ^ 2) := by
      filter_upwards [hslice] with y hy
      by_cases hhy : h y = 0
      · simp [hhy]
      · obtain ⟨S, _, hSi, hSsub, hSle⟩ := hy hhy
        have hEm : MeasurableSet {q : Vec3 | insertCoord l q y.1 ∈ E} :=
          hE.preimage (by simp only [insertCoord_def]; fun_prop)
        rw [lintegral_indicator_inv_norm_eq hEm (hSi.mono_set hSsub)]
        have hint : (∫ q in {q : Vec3 | insertCoord l q y.1 ∈ E}, ‖q‖⁻¹) ≤ C :=
          (setIntegral_mono_set hSi (ae_of_all _ fun _ ↦ by positivity)
            (Eventually.of_forall hSsub)).trans hSle
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          have hfac : 0 ≤ (m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hint hfac])
    calc
      _ ≤ ∫⁻ y : ConfigSpace m, ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) *
            ENNReal.ofReal (‖h y‖ ^ 2) ∂volume := lintegral_mono_ae hbound
      _ = ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) *
            ∫⁻ y : ConfigSpace m, ENNReal.ofReal (‖h y‖ ^ 2) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2) := by
          rw [lp_lintegral_ofReal_norm_sq h, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨memLp_two_of_lintegral_norm_sq_le hm_fn hle, ?_⟩
  rw [← ENNReal.toReal_pow, ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hm_fn]
  have hnn : 0 ≤ (m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2 := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hnn)

theorem norm_sq_indicator_aPlusTerm_ge_of_shellIoo3_subset
    {m : ℕ} (l : Fin (m + 1)) {E : Set (PhotonMomenta (m + 1))} (hE : MeasurableSet E)
    (h : SectorHilbert m)
    (hlp : MemLp ((E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ᵐ y : ConfigSpace m ∂volume, h y ≠ 0 →
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ shellIoo3 a b ⊆ {q : Vec3 | insertCoord l q y.1 ∈ E} ∧
        C ≤ 2 * Real.pi * (b ^ 2 - a ^ 2)) :
    (m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2 ≤
      (eLpNorm ((E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)) 2 volume).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hlp.aestronglyMeasurable]
  have hge : ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2) ≤
      ∫⁻ x : ConfigSpace (m + 1), ENNReal.ofReal
        (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h) x‖ ^ 2) ∂volume := by
    rw [lintegral_norm_sq_indicator_aPlusTerm l hE (Lp.aestronglyMeasurable h)]
    have hpoint : ∀ᵐ y : ConfigSpace m ∂volume,
        ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) * ENNReal.ofReal (‖h y‖ ^ 2) ≤
          ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2) *
            ∫⁻ q : Vec3, {q : Vec3 | insertCoord l q y.1 ∈ E}.indicator
              (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q ∂volume := by
      filter_upwards [hslice] with y hy
      by_cases hhy : h y = 0
      · simp [hhy]
      · obtain ⟨a, b, ha, hab, hsub, hCle⟩ := hy hhy
        have hind : ENNReal.ofReal (2 * Real.pi * (b ^ 2 - a ^ 2)) ≤
            ∫⁻ q : Vec3, {q : Vec3 | insertCoord l q y.1 ∈ E}.indicator
              (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q ∂volume := by
          rw [← integral_shellIoo3_inv_norm ha hab,
            ← lintegral_indicator_inv_norm_eq (measurableSet_shellIoo3 a b)
              (integrableOn_inv_norm_shellIoo3 a b)]
          exact lintegral_mono fun q ↦
            Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) q
        calc
          ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) * ENNReal.ofReal (‖h y‖ ^ 2)
            = ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2) * ENNReal.ofReal C := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2) *
                ENNReal.ofReal (2 * Real.pi * (b ^ 2 - a ^ 2)) := by gcongr
          _ ≤ _ := by gcongr
    calc
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C * ‖h‖ ^ 2)
        = ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) *
            ∫⁻ y : ConfigSpace m, ENNReal.ofReal (‖h y‖ ^ 2) ∂volume := by
          rw [lp_lintegral_ofReal_norm_sq h, ← ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ y : ConfigSpace m, ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * C) *
            ENNReal.ofReal (‖h y‖ ^ 2) ∂volume :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := lintegral_mono_ae hpoint
  have hfin : (∫⁻ x : ConfigSpace (m + 1), ENNReal.ofReal
      (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h) x‖ ^ 2) ∂volume) ≠ ⊤ := by
    rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq hlp.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hlp.eLpNorm_lt_top.ne
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hfin hge)

theorem ae_disjoint_aPlusTerm_shellPiece {N : ℕ} (l : Fin (N + 1))
    {i₁ i₂ : Fin N → ℕ} (hi : i₁ ≠ i₂) (g : SectorHilbert N) :
    ∀ᵐ x : ConfigSpace (N + 1) ∂volume,
      aPlusTerm N l (shellPiece N i₁ g) x = 0 ∨ aPlusTerm N l (shellPiece N i₂ g) x = 0 := by
  filter_upwards [(quasiMeasurePreserving_removeCoord_add l).ae (coeFn_shellPiece N i₁ g),
    (quasiMeasurePreserving_removeCoord_add l).ae (coeFn_shellPiece N i₂ g)] with x hx₁ hx₂
  by_cases hmem : removeCoord l x.1 ∈ shellBox N i₁
  · right
    have hnot : (removeCoord l x.1, x.2 + x.1 l) ∉ shellBox N i₂ ×ˢ (Set.univ : Set Vec3) :=
      fun hm ↦ Set.disjoint_left.mp (disjoint_shellBox_of_ne hi) hmem hm.1
    rw [aPlusTerm_apply, hx₂, Set.indicator_of_notMem hnot, mul_zero]
  · left
    have hnot : (removeCoord l x.1, x.2 + x.1 l) ∉ shellBox N i₁ ×ˢ (Set.univ : Set Vec3) :=
      fun hm ↦ hmem hm.1
    rw [aPlusTerm_apply, hx₁, Set.indicator_of_notMem hnot, mul_zero]

private theorem indicator_setFAt_aPlusTerm_ae_eq_shellEAt_shellPiece {N : ℕ} (hN : 1 ≤ N)
    (r : Fin (N + 1)) (i : Fin N → ℕ) (g : SectorHilbert N) :
    (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm N r (shellPiece N i (projTComplSector N g))) =ᵐ[volume]
      (shellEAt N r ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm N r (shellPiece N i (projTComplSector N g))) := by
  let h₀ : ConfigSpace N → ℂ := (shellBox N i ×ˢ (Set.univ : Set Vec3)).indicator
    (indicatorTCompl N g)
  have hh₀_ae : shellPiece N i (projTComplSector N g) =ᵐ[volume] h₀ := by
    filter_upwards [coeFn_shellPiece N i (projTComplSector N g),
      coeFn_projTComplSector N g] with y hy₁ hy₂
    rw [hy₁]; by_cases hys : y ∈ shellBox N i ×ˢ (Set.univ : Set Vec3) <;> simp [h₀, hys, hy₂]
  have hh₀_vanish : ∀ y : ConfigSpace N, y.1 ∈ setF N → h₀ y = 0 := by
    intro y hyF
    have hynot : y ∉ (setF N)ᶜ ×ˢ (Set.univ : Set Vec3) := fun hm ↦ hm.1 hyF
    by_cases hys : y ∈ shellBox N i ×ˢ (Set.univ : Set Vec3) <;>
      simp [h₀, hys, indicatorTCompl_apply, Set.indicator_of_notMem hynot]
  have h1 := (aPlusTerm_congr_ae r hh₀_ae).indicator (s := setFAt N r ×ˢ (Set.univ : Set Vec3))
  have h2 := (aPlusTerm_congr_ae r hh₀_ae).indicator (s := shellEAt N r ×ˢ (Set.univ : Set Vec3))
  rw [indicator_setFAt_aPlusTerm_eq_shellEAt hN r hh₀_vanish] at h1
  exact h1.trans h2.symm

/-- For every $N$, $r$, $i$, and $g$, the diagonal shell creation piece lies in $L^2$. -/
theorem memLp_diag_shell (N : ℕ) (r : Fin (N + 1)) (i : Fin N → ℕ) (g : SectorHilbert N) :
    MemLp ((setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusTerm N r (shellPiece N i (projTComplSector N g)))) 2 volume := by
  let Rmax : ℝ := Real.exp (pWeightNat N (fun j ↦ i j + 1))
  refine (memLp_and_norm_sq_indicator_aPlusTerm_le r (measurableSet_setFAt N r)
    (shellPiece N i (projTComplSector N g)) (C := 2 * Real.pi * Rmax ^ 2) (by positivity) ?_).1
  filter_upwards [coeFn_shellPiece N i (projTComplSector N g)] with y hy hne
  have hys := mem_shellBox_of_shellPiece_ne_zero hy hne
  refine ⟨ball3 Rmax, measurableSet_ball3 Rmax, integrableOn_inv_norm_ball3 Rmax,
    fun q hq ↦ ?_, (integral_ball3_inv_norm (Real.exp_pos _).le).le⟩
  rw [mem_ball3_iff]
  exact ((mem_shellIoo3_iff _ _ q).mp
      ((insertCoord_mem_shellEAt_iff N r q y.1).mp ((mem_setFAt_iff N r _).mp hq).2)).2.trans_le
    (Real.exp_le_exp.mpr (pWeight_le_pWeightNat_succ_of_mem_shellBox hys))

/-- **Diagonal single-shell lower bound** (`\label{F_n_A_n_lower_bound_v1}`). -/
theorem diag_shell_norm_sq_ge {N : ℕ} (hN : 1 ≤ N) (r : Fin (N + 1)) (i : Fin N → ℕ)
    (g : SectorHilbert N) :
    2 * Real.pi / (N + 1 : ℝ) * Real.exp (pWeightNat N i) *
        ‖shellPiece N i (projTComplSector N g)‖ ^ 2 ≤
      (eLpNorm ((setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm N r (shellPiece N i (projTComplSector N g)))) 2 volume).toReal ^ 2 := by
  let g' := shellPiece N i (projTComplSector N g)
  have hae := indicator_setFAt_aPlusTerm_ae_eq_shellEAt_shellPiece hN r i g
  rw [eLpNorm_congr_ae hae]
  have hge := norm_sq_indicator_aPlusTerm_ge_of_shellIoo3_subset r (measurableSet_shellEAt N r) g'
    ((memLp_diag_shell N r i g).ae_eq hae) (C := 2 * Real.pi * Real.exp (pWeightNat N i))
    (by positivity) (by
      filter_upwards [coeFn_shellPiece N i (projTComplSector N g)] with y hy hne
      have hys := mem_shellBox_of_shellPiece_ne_zero hy hne
      have hp_le := pWeightNat_le_pWeight_of_mem_shellBox hys
      refine ⟨Real.exp (pWeight N y.1 / 2), Real.exp (pWeight N y.1), (Real.exp_pos _).le,
        Real.exp_le_exp.mpr (by linarith [pWeight_pos N y.1]),
        fun q hq ↦ (insertCoord_mem_shellEAt_iff N r q y.1).mpr hq, ?_⟩
      rw [← integral_shellIoo3_inv_norm (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (by linarith [pWeight_pos N y.1]))]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp_le) (by positivity)).trans
        (integral_exp_shell_inv_norm ((log_two_le_pWeightNat N i).trans hp_le)))
  linarith [show (N + 1 : ℝ)⁻¹ * (2 * Real.pi * Real.exp (pWeightNat N i)) * ‖g'‖ ^ 2 =
    2 * Real.pi / (N + 1 : ℝ) * Real.exp (pWeightNat N i) * ‖g'‖ ^ 2 by ring]

/-- Finite sums of the diagonal shell pieces lie in $L^2$. -/
theorem memLp_diag_sum (N : ℕ) (s : Finset (Fin N → ℕ)) (g : SectorHilbert N) :
    MemLp (∑ i ∈ s, ∑ r : Fin (N + 1),
        (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
          (aPlusTerm N r (shellPiece N i (projTComplSector N g)))) 2 volume :=
  memLp_finset_sum_local s fun i _ ↦ memLp_finset_sum_local Finset.univ fun r _ ↦
    memLp_diag_shell N r i g

/-- **Diagonal finite-sum lower bound** (`\label{F_n_A_n_lower_bound_sum}`). -/
theorem diag_sum_norm_sq_ge {N : ℕ} (hN : 1 ≤ N) (s : Finset (Fin N → ℕ)) (g : SectorHilbert N) :
    (∑ i ∈ s, 2 * Real.pi * Real.exp (pWeightNat N i) *
        ‖shellPiece N i (projTComplSector N g)‖ ^ 2) ≤
      (eLpNorm (∑ i ∈ s, ∑ r : Fin (N + 1),
          (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
            (aPlusTerm N r (shellPiece N i (projTComplSector N g)))) 2 volume).toReal ^ 2 := by
  let u : (Fin N → ℕ) × Fin (N + 1) → ConfigSpace (N + 1) → ℂ := fun p ↦
    (setFAt N p.2 ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusTerm N p.2 (shellPiece N p.1 (projTComplSector N g)))
  let t : Finset ((Fin N → ℕ) × Fin (N + 1)) := s ×ˢ Finset.univ
  rw [(Finset.sum_product s Finset.univ u).symm]
  have hsum_lp : MemLp (∑ p ∈ t, u p) 2 volume :=
    memLp_finset_sum_local t fun p _ ↦ memLp_diag_shell N p.2 p.1 g
  rw [← ENNReal.toReal_pow, ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hsum_lp.aestronglyMeasurable]
  have hdisj : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → ∀ᵐ x ∂volume, u p x = 0 ∨ u q x = 0 := by
    intro p _ q _ hpq
    by_cases hr : p.2 = q.2
    · filter_upwards [ae_disjoint_aPlusTerm_shellPiece p.2 (fun hi ↦ hpq (Prod.ext hi hr))
        (projTComplSector N g)] with x hx
      dsimp [u]; rw [← hr]
      rcases hx with h0 | h0
      · left; by_cases hxF : x ∈ setFAt N p.2 ×ˢ (Set.univ : Set Vec3) <;> simp [hxF, h0]
      · right; by_cases hxF : x ∈ setFAt N p.2 ×ˢ (Set.univ : Set Vec3) <;> simp [hxF, h0]
    · refine Eventually.of_forall fun x ↦ ?_
      dsimp [u]
      by_cases hxp : x.1 ∈ setFAt N p.2
      · right; exact Set.indicator_of_notMem
          (fun (hm : x ∈ setFAt N q.2 ×ˢ Set.univ) ↦
            Set.disjoint_left.mp (disjoint_setFAt_of_ne hr) hxp hm.1) _
      · left; exact Set.indicator_of_notMem (fun (hm : x ∈ setFAt N p.2 ×ˢ Set.univ) ↦ hxp hm.1) _
  rw [lintegral_norm_sq_sum_of_ae_disjoint t
    (fun p _ ↦ (memLp_diag_shell N p.2 p.1 g).aestronglyMeasurable) hdisj,
    ENNReal.toReal_sum (fun p _ ↦ by
      rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq
        (memLp_diag_shell N p.2 p.1 g).aestronglyMeasurable]
      exact ENNReal.pow_ne_top (memLp_diag_shell N p.2 p.1 g).eLpNorm_lt_top.ne),
    Finset.sum_product]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    2 * Real.pi * Real.exp (pWeightNat N i) * ‖shellPiece N i (projTComplSector N g)‖ ^ 2
      = (N + 1 : ℝ) * (2 * Real.pi / (N + 1 : ℝ) * Real.exp (pWeightNat N i) *
          ‖shellPiece N i (projTComplSector N g)‖ ^ 2) := by
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp
    _ = ∑ _r : Fin (N + 1), 2 * Real.pi / (N + 1 : ℝ) * Real.exp (pWeightNat N i) *
          ‖shellPiece N i (projTComplSector N g)‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ r : Fin (N + 1), (∫⁻ x, ENNReal.ofReal (‖u (i, r) x‖ ^ 2) ∂volume).toReal := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq
          (memLp_diag_shell N r i g).aestronglyMeasurable, ENNReal.toReal_pow]
        exact diag_shell_norm_sq_ge hN r i g

end Papers.arxiv_2311_12870
end
end
