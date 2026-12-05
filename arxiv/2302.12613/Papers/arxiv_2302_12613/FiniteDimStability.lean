module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.FiniteDimSemigroup
public import Papers.arxiv_2302_12613.MatrixStability

/-!
# Cooperative Finite-Dimensional Autonomous FDEs: Smith Decomposition and Monotone Semiflow

This module formalizes the quasimonotone condition `(K)`, Smith's Lemma 5.1.2 diagonal-plus-positive
decomposition, cooperative differential-inequality comparison, and monotonicity of the solution
semigroup `fdeSemigroup` for Section 2 of Xiao-Qiang Zhao, *The Linear Stability and Basic
Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613`), under standard Lean axioms.

## Main declarations

* `IsQuasimonotoneK`: quasimonotone condition `(K)` for
  `L : C([-\tau, 0], \mathbb{R}^m) \to \mathbb{R}^m`
* `isMetzler_constEvalMatrix_of_isQuasimonotoneK`: `\hat{L}` is Metzler under `(K)`
* `exists_diag_add_positive_of_isQuasimonotoneK`: Smith's Lemma 5.1.2 decomposition
* `nonneg_of_isQuasimonotoneK_hasDerivWithinAt_ge`: cooperative comparison lemma
* `isPositive_fdeSemigroup_of_isQuasimonotoneK`, `fdeSemigroup_monotone_of_isQuasimonotoneK`:
  positivity and monotonicity of `fdeSemigroup` under `(K)`

## Source correspondence

* `main.tex`, Section 2 (lines 142–170):
  quasimonotone condition `(K)`, monotone semiflow (Smith Theorem 5.1.1), and Smith's
  decomposition (Lemma 5.1.2).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-- Quasimonotone condition `(K)` for $L \in \mathcal{L}(C([-\tau, 0], \mathbb{R}^m),
\mathbb{R}^m)$: $\phi \ge 0 \wedge \phi_i(0) = 0 \implies L_i(\phi) \ge 0$. -/
def IsQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : Prop :=
  ∀ (ϕ : C(Icc (-τ) 0, Fin m → ℝ)), 0 ≤ ϕ → ∀ i : Fin m,
    ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i = 0 → 0 ≤ L ϕ i

theorem isQuasimonotoneK_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    IsQuasimonotoneK hτ L =
      (∀ (ϕ : C(Icc (-τ) 0, Fin m → ℝ)), 0 ≤ ϕ → ∀ i : Fin m,
        ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i = 0 → 0 ≤ L ϕ i) := rfl

@[simp, grind =] theorem isQuasimonotoneK_iff {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} :
    IsQuasimonotoneK hτ L ↔
      ∀ (ϕ : C(Icc (-τ) 0, Fin m → ℝ)), 0 ≤ ϕ → ∀ i : Fin m,
        ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i = 0 → 0 ≤ L ϕ i := Iff.rfl

/-- If $L$ satisfies condition `(K)`, then $\hat{L}$ is a Metzler matrix. -/
theorem isMetzler_constEvalMatrix_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    (constEvalMatrix L).IsMetzler := fun i j hij ↦
  hK (constHistory τ m (Pi.single j 1))
    (constHistory_monotone τ m (Pi.single_nonneg.mpr zero_le_one)) i (by simp [hij])

/-- **Smith's Lemma 5.1.2 decomposition**: $L$ satisfies `(K)` implies existence of diagonal $d$
and positive $\bar{L}$ with $L(\phi)_i = d_i \phi_i(0) + \bar{L}(\phi)_i$. -/
theorem exists_diag_add_positive_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    ∃ (d : Fin m → ℝ) (Lbar : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)),
      (∀ ϕ, 0 ≤ ϕ → 0 ≤ Lbar ϕ) ∧
        ∀ (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (i : Fin m),
          L ϕ i = d i * ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i + Lbar ϕ i := by
  let t₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  let d : Fin m → ℝ := fun _ ↦ -‖L‖
  let D_op : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun ϕ i ↦ d i * ϕ t₀ i
        map_add' := fun ϕ ψ ↦ by ext i; simp [mul_add]
        map_smul' := fun c ϕ ↦ by ext i; simp [mul_left_comm] }
      ‖L‖
      (fun ϕ ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg ϕ))).mpr
        fun i ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, d, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_norm]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (ϕ t₀) i).trans (ϕ.norm_coe_le_norm t₀)) (norm_nonneg L))
  let Lbar := L - D_op
  refine ⟨d, Lbar, fun ϕ hϕ i ↦ ?_, fun ϕ i ↦ by
    change L ϕ i = d i * ϕ t₀ i + (L ϕ i - d i * ϕ t₀ i); ring⟩
  have hϕ0 : 0 ≤ ϕ t₀ i := hϕ t₀ i
  rcases hϕ0.eq_or_lt with h0 | hpos
  · have h0' : ϕ t₀ i = 0 := h0.symm
    have hLi := hK ϕ hϕ i h0'
    change 0 ≤ L ϕ i - (-‖L‖ * ϕ t₀ i)
    rw [h0', mul_zero, sub_zero]
    exact hLi
  · let ψ : C(Icc (-τ) 0, Fin m → ℝ) :=
      ⟨fun θ j ↦ if j = i then max (ϕ θ i - ϕ t₀ i) 0 else ϕ θ j, by
        rw [continuous_pi_iff]; intro j
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          exact (((continuous_apply j).comp ϕ.continuous).sub continuous_const).max
            continuous_const
        · simp only [hji, ↓reduceIte]; exact (continuous_apply j).comp ϕ.continuous⟩
    have hψ_nn : 0 ≤ ψ := fun θ j ↦ by
      change 0 ≤ (if j = i then max (ϕ θ i - ϕ t₀ i) 0 else ϕ θ j)
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte]; exact hϕ θ j
    have hψ_zero : ψ t₀ i = 0 := by simp [ψ]
    have hLψ : 0 ≤ L ψ i := hK ψ hψ_nn i hψ_zero
    have hdiff_norm : ‖ϕ - ψ‖ ≤ ϕ t₀ i := by
      refine (ContinuousMap.norm_le _ hpos.le).mpr fun θ ↦
        (pi_norm_le_iff_of_nonneg hpos.le).mpr fun j ↦ ?_
      change |ϕ θ j - (if j = i then max (ϕ θ i - ϕ t₀ i) 0 else ϕ θ j)| ≤ ϕ t₀ i
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        by_cases hle : ϕ θ j ≤ ϕ t₀ j
        · have hθ_nn : 0 ≤ ϕ θ j := hϕ θ j
          rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, abs_of_nonneg hθ_nn]; exact hle
        · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hle)), sub_sub_cancel, abs_of_pos hpos]
      · simp only [hji, ↓reduceIte, sub_self, abs_zero]; exact hpos.le
    have hsub_le : |L (ϕ - ψ) i| ≤ ‖L‖ * ϕ t₀ i :=
      ((norm_le_pi_norm (L (ϕ - ψ)) i).trans (L.le_opNorm (ϕ - ψ))).trans
        (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg L))
    have hLϕ : L ϕ i = L ψ i + L (ϕ - ψ) i := by
      have h1 : ψ + (ϕ - ψ) = ϕ := add_sub_cancel ψ ϕ
      simpa only [map_add, Pi.add_apply] using congrFun (congrArg (⇑L) h1.symm) i
    have hlow : -(‖L‖ * ϕ t₀ i) ≤ L (ϕ - ψ) i := (abs_le.mp hsub_le).1
    change 0 ≤ L ϕ i - (-‖L‖ * ϕ t₀ i)
    linarith

/-- **Cooperative FDE comparison lemma**: if $L$ satisfies condition `(K)` and $u$ is continuous
on $[-\tau, \infty)$ with $u|_{[-\tau, 0]} \ge 0$ and right-derivative $u'(t) \ge L(u_t)$ on
$[0, \infty)$, then $u(s) \ge 0$ for all $s \ge -\tau$. -/
theorem nonneg_of_isQuasimonotoneK_hasDerivWithinAt_ge {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L)
    {u du : ℝ → Fin m → ℝ} (hu : ContinuousOn u (Ici (-τ)))
    (hinit : ∀ θ : Icc (-τ) 0, 0 ≤ u θ.1)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (du t) (Ici 0) t)
    (hineq : ∀ (t : ℝ) (ht : 0 ≤ t), L (historyMap u hu t ht) ≤ du t)
    {s : ℝ} (hs : -τ ≤ s) : 0 ≤ u s := by
  obtain ⟨d, Lbar, hLbar_pos, hdecomp⟩ := exists_diag_add_positive_of_isQuasimonotoneK hτ hK
  suffices hall : ∀ (ε : ℝ), 0 < ε → ∀ r ≥ -τ, ∀ i : Fin m,
      -ε * Real.exp ((‖Lbar‖ + (∑ j : Fin m, |d j|) + 1) * max r 0) < u r i by
    intro i
    change 0 ≤ u s i
    by_contra! hneg
    set C : ℝ := ‖Lbar‖ + (∑ j : Fin m, |d j|) + 1
    set ε : ℝ := (-u s i) / (2 * Real.exp (C * max s 0))
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
    have hgt := hall ε hε_pos s hs i
    have heq : -ε * Real.exp (C * max s 0) = u s i / 2 := by
      dsimp only [ε]; field_simp [(Real.exp_pos _).ne']
    linarith
  intro ε hε
  set C : ℝ := ‖Lbar‖ + (∑ j : Fin m, |d j|) + 1
  have hC_gt : ∀ i : Fin m, ‖Lbar‖ + d i < C := fun i ↦ by
    have hle : d i ≤ ∑ j : Fin m, |d j| :=
      (le_abs_self (d i)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (d j))
        (Finset.mem_univ i))
    dsimp only [C]; linarith
  let g : ℝ → ℝ := fun r ↦ -ε * Real.exp (C * max r 0)
  let B : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ i : Fin m, u r i ≤ g r}
  by_cases hB_empty : B = ∅
  · intro r hr i
    by_cases hr0 : r ≤ 0
    · have h0 : 0 ≤ u r i := hinit ⟨r, hr, hr0⟩ i
      have hg_neg : g r < 0 := by
        simp only [g, max_eq_right hr0, mul_zero, Real.exp_zero, mul_one]; linarith
      linarith
    · by_contra! hle
      exact Set.notMem_empty r (hB_empty ▸ ⟨(not_le.mp hr0).le, i, hle⟩)
  · exfalso
    obtain ⟨s₀, hs₀B⟩ := Set.nonempty_iff_ne_empty.mpr hB_empty
    set t₁ := sInf B
    have hB_bdd : BddBelow B := ⟨0, fun r hr ↦ hr.1⟩
    have ht₁_nn : 0 ≤ t₁ := le_csInf ⟨s₀, hs₀B⟩ fun r hr ↦ hr.1
    have hB_closed : IsClosed B := by
      let u_ext : ℝ → Fin m → ℝ := fun r ↦ u (max r (-τ))
      have hu_ext_cont : Continuous u_ext :=
        hu.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
      have hu_ext_eq : ∀ r : ℝ, 0 ≤ r → u_ext r = u r := fun r hr ↦ by
        simp [u_ext, max_eq_left (by linarith : -τ ≤ r)]
      have heq : B = Ici 0 ∩ ⋃ i : Fin m, {r : ℝ | u_ext r i ≤ g r} := by
        ext r; simp only [B, mem_inter_iff, mem_Ici, mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨hr, i, hi⟩; exact ⟨hr, i, by rwa [hu_ext_eq r hr]⟩
        · rintro ⟨hr, i, hi⟩; exact ⟨hr, i, by rwa [hu_ext_eq r hr] at hi⟩
      rw [heq]
      refine isClosed_Ici.inter (isClosed_iUnion_of_finite fun i ↦ isClosed_le ?_ ?_)
      · exact (continuous_apply i).comp hu_ext_cont
      · exact continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.max continuous_const)))
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨s₀, hs₀B⟩ hB_bdd
    obtain ⟨_, i₀, hi₀_le⟩ := ht₁_mem
    have ht₁_pos : 0 < t₁ := by
      rcases ht₁_nn.eq_or_lt with heq0 | hpos
      · have hu0 : 0 ≤ u 0 i₀ := hinit ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i₀
        have hg0 : g 0 = -ε := by simp [g]
        rw [← heq0, hg0] at hi₀_le; linarith
      · exact hpos
    have hlt_before : ∀ r ∈ Icc (-τ) t₁, r < t₁ → ∀ j : Fin m, g r < u r j :=
        fun r hr hlt j ↦ by
      by_cases hr0 : r < 0
      · have hinit_j : 0 ≤ u r j := hinit ⟨r, hr.1, hr0.le⟩ j
        have hgr : g r = -ε := by simp [g, max_eq_right hr0.le]
        linarith
      · by_contra! hle
        exact hlt.not_ge (csInf_le hB_bdd ⟨not_lt.mp hr0, j, hle⟩)
    have hge_seg : ∀ θ : Icc (-τ) 0, ∀ j : Fin m, g t₁ ≤ u (t₁ + θ.1) j := fun θ j ↦ by
      have hgm : g t₁ ≤ g (t₁ + θ.1) := by
        dsimp only [g]
        have hmax : max (t₁ + θ.1) 0 ≤ max t₁ 0 :=
          max_le (by linarith [θ.2.2, le_max_left t₁ 0]) (le_max_right t₁ 0)
        have hexp : Real.exp (C * max (t₁ + θ.1) 0) ≤ Real.exp (C * max t₁ 0) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax (by dsimp only [C]; positivity))
        nlinarith
      rcases θ.2.2.eq_or_lt with hθ0 | hθ_neg
      · rw [hθ0, add_zero]; by_contra! hlt
        have hu0 : g 0 < u 0 j := hlt_before 0 ⟨neg_nonpos.mpr hτ, ht₁_pos.le⟩ ht₁_pos j
        have hcont_u : ContinuousOn (fun r ↦ u r j) (Icc 0 t₁) :=
          (continuous_apply j).continuousOn.comp
            (hu.mono fun r hr ↦ by simp only [mem_Ici]; linarith [hr.1])
            (Set.mapsTo_univ _ _)
        have hcont_sub : ContinuousOn (fun r ↦ u r j - g r) (Icc 0 t₁) :=
          hcont_u.sub (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.max continuous_const)))).continuousOn
        have hmem0 : (0 : ℝ) ∈ Icc (u t₁ j - g t₁) (u 0 j - g 0) := ⟨by linarith, by linarith⟩
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' ht₁_pos.le hcont_sub hmem0
        dsimp only at hr_eq
        have hr_lt : r < t₁ := hr_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hr_eq; linarith
        exact (hlt_before r ⟨by linarith [hr_mem.1], hr_mem.2⟩ hr_lt j).ne' (sub_eq_zero.mp hr_eq)
      · exact hgm.trans (hlt_before (t₁ + θ.1)
          ⟨by linarith [ht₁_pos, θ.2.1], by linarith [hθ_neg]⟩ (by linarith) j).le
    have hui₀_eq : u t₁ i₀ = g t₁ :=
      le_antisymm hi₀_le (by simpa using hge_seg ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i₀)
    have hderiv_u : HasDerivWithinAt (fun r ↦ u r i₀) (du t₁ i₀) (Iio t₁) t₁ := by
      have ht₁_mem_Ici : Ici (0 : ℝ) ∈ 𝓝 t₁ := Ici_mem_nhds ht₁_pos
      have hu_at : HasDerivAt (fun r ↦ u r i₀) (du t₁ i₀) t₁ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
          i₀).hasFDerivAt.comp_hasDerivWithinAt t₁ (hderiv t₁ ht₁_pos.le)).hasDerivAt
          ht₁_mem_Ici
      exact hu_at.hasDerivWithinAt
    have hderiv_g : HasDerivAt g (C * g t₁) t₁ := by
      have hd : HasDerivAt (fun r : ℝ ↦ -ε * Real.exp (C * r))
          (-ε * (Real.exp (C * t₁) * C)) t₁ := by
        simpa [id_eq] using (((hasDerivAt_id t₁).const_mul C).exp).const_mul (-ε)
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv
        (by simp [g, max_eq_left ht₁_pos.le]; ring)
      filter_upwards [Ioi_mem_nhds ht₁_pos] with r (hr : 0 < r) using by
        simp [g, max_eq_left hr.le]
    have hslope_le : du t₁ i₀ - C * g t₁ ≤ 0 := by
      have hd_sub := (hderiv_u.sub hderiv_g.hasDerivWithinAt)
      rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_eq_left.mpr
        (Set.disjoint_singleton_right.mpr (lt_irrefl t₁))] at hd_sub
      refine le_of_tendsto hd_sub ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
      rw [slope_def_field]
      change ((u r i₀ - g r) - (u t₁ i₀ - g t₁)) / (r - t₁) ≤ 0
      rw [hui₀_eq, sub_self, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_pos.mpr (hlt_before r ⟨by linarith [hr.1], hr.2.le⟩ hr.2 i₀)).le
        (sub_neg.mpr hr.2).le
    have hg_neg_t₁ : g t₁ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) (Real.exp_pos _)
    let ht₁_map := historyMap u hu t₁ ht₁_pos.le
    let c_one : C(Icc (-τ) 0, Fin m → ℝ) := constHistory τ m (fun _ ↦ 1)
    have hH_ge : 0 ≤ ht₁_map + (-g t₁) • c_one := fun θ j ↦ by
      change 0 ≤ u (t₁ + θ.1) j + (-g t₁) * 1
      rw [mul_one]; linarith [hge_seg θ j]
    have hLbar_ge : g t₁ * ‖Lbar‖ ≤ Lbar ht₁_map i₀ := by
      have hpos_add : 0 ≤ Lbar (ht₁_map + (-g t₁) • c_one) i₀ := hLbar_pos _ hH_ge i₀
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos_add
      have hc_norm : ‖c_one‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun θ ↦
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
            change |constHistory τ m (fun _ ↦ 1) θ j| ≤ 1; simp
      have hLbar_c : |Lbar c_one i₀| ≤ ‖Lbar‖ :=
        ((norm_le_pi_norm (Lbar c_one) i₀).trans (Lbar.le_opNorm c_one)).trans
          (mul_le_of_le_one_right (norm_nonneg Lbar) hc_norm)
      have hmul : (-g t₁) * Lbar c_one i₀ ≤ (-g t₁) * ‖Lbar‖ :=
        mul_le_mul_of_nonneg_left (abs_le.mp hLbar_c).2 (by linarith)
      linarith
    have hHt₁_zero : ht₁_map ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i₀ = g t₁ := by
      change u (t₁ + 0) i₀ = g t₁; rw [add_zero, hui₀_eq]
    have hL_val : L ht₁_map i₀ = d i₀ * g t₁ + Lbar ht₁_map i₀ := by
      rw [hdecomp ht₁_map i₀, hHt₁_zero]
    have hL_le_du : L ht₁_map i₀ ≤ du t₁ i₀ := hineq t₁ ht₁_pos.le i₀
    linarith [mul_lt_mul_of_neg_right (hC_gt i₀) hg_neg_t₁]

/-- **Positivity of the linear cooperative FDE semiflow** (Smith, Theorem 5.1.1). -/
theorem isPositive_fdeSemigroup_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L)
    (t : ℝ≥0) {ϕ : C(Icc (-τ) 0, Fin m → ℝ)} (hϕ : 0 ≤ ϕ) :
    0 ≤ fdeSemigroup hτ L t ϕ := by
  classical
  obtain ⟨hinit, hu, hderiv⟩ := isLinearFdeSol_fdeSolution hτ L ϕ
  let du : ℝ → Fin m → ℝ := fun s ↦
    if hs : 0 ≤ s then L (historyMap (fdeSolution hτ L ϕ) hu s hs) else 0
  intro θ
  change 0 ≤ fdeSolution hτ L ϕ ((t : ℝ) + θ.1)
  exact nonneg_of_isQuasimonotoneK_hasDerivWithinAt_ge hτ hK hu (du := du)
    (fun r ↦ by rw [hinit r]; exact hϕ r)
    (fun s hs ↦ by simpa only [du, dite_eq_left hs] using hderiv s hs)
    (fun s hs ↦ by simp only [du, dite_eq_left hs]; exact le_rfl)
    (by linarith [t.coe_nonneg, θ.2.1])

/-- **Monotonicity of the linear cooperative FDE semiflow** (Smith, Theorem 5.1.1). -/
theorem fdeSemigroup_monotone_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) (t : ℝ≥0) :
    Monotone (fdeSemigroup hτ L t) := fun ϕ₁ ϕ₂ hle θ i ↦ by
  have hsub_nn : 0 ≤ ϕ₂ - ϕ₁ := fun r j ↦ sub_nonneg.mpr (hle r j)
  have h := isPositive_fdeSemigroup_of_isQuasimonotoneK hτ hK t hsub_nn θ i
  change 0 ≤ fdeSemigroup hτ L t (ϕ₂ - ϕ₁) θ i at h
  rw [map_sub, ContinuousMap.sub_apply, Pi.sub_apply, sub_nonneg] at h
  exact h

end Papers.arxiv_2302_12613
