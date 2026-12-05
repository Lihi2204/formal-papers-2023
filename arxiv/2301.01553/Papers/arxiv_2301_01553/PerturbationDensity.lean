module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Ichiki, "Non-density of C0-Stable
   Mappings on Non-compact Manifolds", arXiv:2301.01553, https://arxiv.org/abs/2301.01553, DOI:
   https://doi.org/10.1093/imrn/rnad288. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01553.StepConstruction

/-!
# Local Perturbations and Density of $\mathscr{U}_d$ (Step 3)

This module formalizes Step 3 of the proof of Theorem 2.2 (`\label{thm:main_a}`) in Shunsuke
Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v1`),
constructing the compactly supported local perturbations $G_{\alpha, c}$ (`perturbation`),
proving Lemma 3.2 (`lemma_3_2`) and Lemma 3.3 (`lemma_3_3`), and establishing that $\mathscr{U}_d$
is dense in $\mathscr{U}$ for every integer $d \ge 2$ (`dense_U_d`).

## Main declarations

- `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.perturbation`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.perturbation_apply`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.perturbation_zero`.
- `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.lemma_3_2`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.lemma_3_3`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.dense_U_d`.

## Source correspondence

- `main.tex`:
  - Section 3, STEP 3 (`\label{thm:contain}`, `\label{thm:summary}`):
    `ExhaustionBumpFamily.perturbation`, `ExhaustionBumpFamily.lemma_3_2`,
    `ExhaustionBumpFamily.lemma_3_3`, `ExhaustionBumpFamily.dense_U_d`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2301_01553

namespace ExhaustionBumpFamily

section Step3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]

/-- The localized smooth perturbation $G_{\alpha, c} = \psi^{-1} \circ (\psi \circ g +
\rho_\alpha c)$ from Step 3 of `main.tex`. -/
@[expose]
noncomputable def perturbation (D : ExhaustionBumpFamily IN IP N P)
    (g : C^∞⟮IN, N; IP, P⟯) (hgV : ∀ y : N, g y ∈ D.V) (α : ℕ)
    (c : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) : C^∞⟮IN, N; IP, P⟯ :=
  Manifold.contMDiffMapMk IN IP
    (fun y ↦ (D.ψ.symm (D.ψ ⟨g y, hgV y⟩ + D.ρ α y • c) : P))
    (by
      have hg_sub : ContMDiff IN IP ∞ (fun y : N ↦ (⟨g y, hgV y⟩ : D.V)) :=
        (ContMDiff.subtypeVal_comp_iff D.V _).mp g.contMDiff
      have hψg : ContMDiff IN 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
          (fun y : N ↦ D.ψ ⟨g y, hgV y⟩) :=
        D.ψ.contMDiff.comp hg_sub
      have hshift : ContMDiff IN 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
          (fun y : N ↦ D.ψ ⟨g y, hgV y⟩ + D.ρ α y • c) :=
        hψg.add ((D.hρ_smooth α).smul contMDiff_const)
      exact contMDiff_subtype_val.comp (D.ψ.symm.contMDiff.comp hshift))

/-- Pointwise evaluation formula for `ExhaustionBumpFamily.perturbation`. -/
theorem perturbation_apply (D : ExhaustionBumpFamily IN IP N P)
    (g : C^∞⟮IN, N; IP, P⟯) (hgV : ∀ y : N, g y ∈ D.V) (α : ℕ)
    (c : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (y : N) :
    D.perturbation g hgV α c y = (D.ψ.symm (D.ψ ⟨g y, hgV y⟩ + D.ρ α y • c) : P) := rfl

/-- Evaluating `ExhaustionBumpFamily.perturbation` at shift `c = 0` recovers `g`. -/
lemma perturbation_zero (D : ExhaustionBumpFamily IN IP N P)
    (g : C^∞⟮IN, N; IP, P⟯) (hgV : ∀ y : N, g y ∈ D.V) (α : ℕ) :
    D.perturbation g hgV α 0 = g := by
  ext y
  simp [perturbation_apply]

/-- **Lemma 3.2 (`\label{thm:contain}`).** Given a basic jet open neighborhood
$M(O') \subseteq C^\infty(N, P)$ of $g$ (with $g(N) \subseteq V$) and $\alpha \in \mathbb{N}$,
there exists $r_\alpha' > 0$ such that $G_{\alpha, c} \in M(O')$ for all
$c \in B^p(0, r_\alpha')$. -/
theorem lemma_3_2 [T2Space N] [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    {g : C^∞⟮IN, N; IP, P⟯} (hgV : ∀ y : N, g y ∈ D.V)
    {k : ℕ} {O' : Set (Manifold.JetSpace IN IP N P k)} (hO' : IsOpen O')
    (hgO' : g ∈ Manifold.jetBasicOpen IN IP k O') (α : ℕ) :
    ∃ r' > 0, ∀ c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) r',
      D.perturbation g hgV α c ∈ Manifold.jetBasicOpen IN IP k O' := by
  let Gfam : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → C^∞⟮IN, N; IP, P⟯ :=
    fun c ↦ D.perturbation g hgV α c
  have hG_prod : ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))).prod IN) IP ∞
      (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) × N ↦ Gfam p.1 p.2) := by
    have hg_sub : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))).prod IN) IP ∞
        (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) × N ↦ (⟨g p.2, hgV p.2⟩ : D.V)) :=
      (ContMDiff.subtypeVal_comp_iff D.V _).mp (g.contMDiff.comp contMDiff_snd)
    have hψg : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))).prod IN)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
        (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) × N ↦ D.ψ ⟨g p.2, hgV p.2⟩) :=
      D.ψ.contMDiff.comp hg_sub
    have hρ : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))).prod IN) 𝓘(ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) × N ↦ D.ρ α p.2) :=
      (D.hρ_smooth α).comp contMDiff_snd
    have hfst : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))).prod IN)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
        (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) × N ↦ p.1) := contMDiff_fst
    exact contMDiff_subtype_val.comp (D.ψ.symm.contMDiff.comp (hψg.add (hρ.smul hfst)))
  have heq : ∀ c : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)),
      Set.EqOn (Gfam c) (Gfam 0) (tsupport (D.ρ α))ᶜ := fun c y hy ↦ by
    have hρ0 : D.ρ α y = 0 := image_eq_zero_of_notMem_tsupport hy
    change D.perturbation g hgV α c y = D.perturbation g hgV α 0 y
    simp [perturbation_apply, hρ0]
  have hG0 : Gfam 0 ∈ Manifold.jetBasicOpen IN IP k O' := by
    rwa [show Gfam 0 = g from D.perturbation_zero g hgV α]
  exact Manifold.exists_pos_forall_mem_jetBasicOpen_of_eqOn_compl_compact
    hG_prod (D.hasCompactSupport_rho α) heq hO' hG0

/-- **Lemma 3.3 (`\label{thm:summary}`).** For every $m \ge 1$ and $d \ge 2$, given $g \in
\mathscr{U}$, a basic jet open neighborhood $M(O')$ of $g$, and the Lemma 3.1 sequence $q'$,
there exist $m + 1$ pairwise distinct indices $\alpha_0, \dots, \alpha_m \in \mathbb{N}$ and a
strictly decreasing sequence of positive radii $r_0' > \dots > r_{m-1}' > 0$ such that
$G_{\alpha_j, c} \in M(O')$ for all $c \in B^p(0, r_j')$ and
$\|\psi(g(q'_{\alpha_{j+1}})) - \psi(g(q'_{\alpha_j}))\| < r_j' / (d - 1)$. -/
theorem lemma_3_3 [T2Space N] [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    {g : C^∞⟮IN, N; IP, P⟯} (hgV : ∀ y : N, g y ∈ D.V)
    {k : ℕ} {O' : Set (Manifold.JetSpace IN IP N P k)} (hO' : IsOpen O')
    (hgO' : g ∈ Manifold.jetBasicOpen IN IP k O')
    {q' : ℕ → N} (hq'_dense : Dense (Set.range fun α : ℕ ↦ (⟨g (q' α), hgV (q' α)⟩ : D.V)))
    {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ (α : Fin (m + 1) → ℕ) (r' : Fin m → ℝ),
      Function.Injective α ∧
      (∀ j : Fin m, 0 < r' j) ∧
      (∀ (j₁ j₂ : Fin m), j₁ < j₂ → r' j₂ < r' j₁) ∧
      (∀ j : Fin m, ∀ c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (r' j),
        D.perturbation g hgV (α j.castSucc) c ∈ Manifold.jetBasicOpen IN IP k O') ∧
      (∀ j : Fin m,
        ‖D.ψ ⟨g (q' (α j.succ)), hgV _⟩ - D.ψ ⟨g (q' (α j.castSucc)), hgV _⟩‖ <
          r' j / ((d : ℝ) - 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hnext_dense : ∀ (S : Finset ℕ) (y₀ : D.V) {ε : ℝ}, 0 < ε →
      ∃ β : ℕ, β ∉ S ∧ ‖D.ψ ⟨g (q' β), hgV _⟩ - D.ψ y₀‖ < ε := by
    intro S y₀ ε hε
    let p := Module.finrank ℝ F
    have hp : 1 ≤ p := D.one_le_finrank_target
    let idx : Fin p := ⟨0, hp⟩
    let v₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single idx (1 : ℝ)
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
    let bad : Finset (EuclideanSpace ℝ (Fin p)) := S.image (fun β ↦ D.ψ ⟨g (q' β), hgV _⟩)
    let line : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ D.ψ y₀ + t • v₀
    have hline_inj : Function.Injective line := fun t₁ t₂ h ↦ by
      have h1 : (t₁ - t₂) • v₀ = 0 := by
        simpa [line, sub_smul, add_sub_add_left_eq_sub] using sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h1 with hsub | hv0
      · exact sub_eq_zero.mp hsub
      · exact False.elim (by have := congrArg norm hv0; simp [hv₀_norm] at this)
    have himg_inf : (line '' Set.Ioo (0 : ℝ) (ε / 2)).Infinite :=
      (Set.Ioo_infinite (half_pos hε)).image hline_inj.injOn
    obtain ⟨w, ⟨t, ht, rfl⟩, hw_not_bad⟩ := (himg_inf.sdiff bad.finite_toSet).nonempty
    have hw_ball : line t ∈ Metric.ball (D.ψ y₀) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [line, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hv₀_norm,
        mul_one]
      linarith [ht.2]
    let W_coord : Set (EuclideanSpace ℝ (Fin p)) := Metric.ball (D.ψ y₀) ε \ (bad : Set _)
    have hU_V_open : IsOpen (D.ψ ⁻¹' W_coord) :=
      (Metric.isOpen_ball.sdiff bad.finite_toSet.isClosed).preimage D.ψ.continuous
    have hU_V_ne : (D.ψ ⁻¹' W_coord).Nonempty := ⟨D.ψ.symm (line t), by
      change D.ψ (D.ψ.symm (line t)) ∈ W_coord
      rw [D.ψ.apply_symm_apply]
      exact ⟨hw_ball, hw_not_bad⟩⟩
    obtain ⟨_, hmem_U, ⟨β, rfl⟩⟩ :=
      (dense_iff_inter_open.mp hq'_dense) (D.ψ ⁻¹' W_coord) hU_V_open hU_V_ne
    refine ⟨β, fun hβS ↦ hmem_U.2 (Finset.mem_image.mpr ⟨β, hβS, rfl⟩), ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hmem_U.1
  induction m with
  | zero =>
    exact ⟨fun _ ↦ 0, Fin.elim0, fun i j _ ↦ Fin.ext (by omega),
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨α, r', hα_inj, hr'_pos, hr'_anti, hr'_cont, hr'_dist⟩ := ih
    obtain ⟨r_raw, hr_raw_pos, hr_raw_cont⟩ := D.lemma_3_2 hgV hO' hgO' (α (Fin.last m))
    let r_new : ℝ :=
      if hm : 0 < m then min r_raw (r' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ / 2) else r_raw
    have hr_new_pos : 0 < r_new := by
      dsimp only [r_new]
      split_ifs with hm
      · exact lt_min hr_raw_pos (half_pos (hr'_pos _))
      · exact hr_raw_pos
    have hr_new_le : r_new ≤ r_raw := by
      dsimp only [r_new]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hr_new_lt : ∀ j : Fin m, r_new < r' j := fun j ↦ by
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
      have hlast : r_new < r' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
        dsimp only [r_new]
        rw [dite_eq_left hm]
        exact (min_le_right _ _).trans_lt (half_lt_self (hr'_pos _))
      by_cases hj : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      · rwa [hj]
      · have hj_lt : j < ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
          apply Fin.lt_def.mpr
          change (j : ℕ) < m - 1
          have h1 : (j : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt j.2
          have h2 : (j : ℕ) ≠ m - 1 := fun h ↦ hj (Fin.ext h)
          omega
        exact hlast.trans (hr'_anti j _ hj_lt)
    let S : Finset ℕ := Finset.univ.image α
    obtain ⟨β, hβ_not_mem, hβ_dist⟩ :=
      hnext_dense S ⟨g (q' (α (Fin.last m))), hgV _⟩ (div_pos hr_new_pos hd_pos)
    let α' : Fin (m + 2) → ℕ := Fin.snoc α β
    let r'' : Fin (m + 1) → ℝ := Fin.snoc r' r_new
    refine ⟨α', r'', ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hEq
      refine Fin.lastCases (fun h ↦ ?_) (fun i₁' h ↦ ?_) i₁ hEq
      · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂' h' ↦ ?_) i₂ h
        exfalso
        simp only [α', Fin.snoc_last, Fin.snoc_castSucc] at h'
        exact hβ_not_mem (Finset.mem_image.mpr ⟨i₂', Finset.mem_univ _, h'.symm⟩)
      · refine Fin.lastCases (fun h' ↦ ?_) (fun i₂' h' ↦ ?_) i₂ h
        · exfalso
          simp only [α', Fin.snoc_last, Fin.snoc_castSucc] at h'
          exact hβ_not_mem (Finset.mem_image.mpr ⟨i₁', Finset.mem_univ _, h'⟩)
        · simp only [α', Fin.snoc_castSucc] at h'
          exact congrArg Fin.castSucc (hα_inj h')
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa only [r'', Fin.snoc_last] using hr_new_pos
      · simpa only [r'', Fin.snoc_castSucc] using hr'_pos j'
    · intro j₁ j₂ hlt
      refine Fin.lastCases (fun h ↦ ?_) (fun j₁' h ↦ ?_) j₁ hlt
      · exact False.elim (not_lt_of_ge (Fin.le_last j₂) h)
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂' h' ↦ ?_) j₂ h
        · simpa only [r'', Fin.snoc_last, Fin.snoc_castSucc] using hr_new_lt j₁'
        · simp only [r'', Fin.snoc_castSucc]
          exact hr'_anti j₁' j₂' (Fin.castSucc_lt_castSucc_iff.mp h')
    · intro j c hc
      refine Fin.lastCases (fun hc' ↦ ?_) (fun j' hc' ↦ ?_) j hc
      · simp only [r'', α', Fin.snoc_last, Fin.snoc_castSucc] at hc' ⊢
        exact hr_raw_cont c (Metric.ball_subset_ball hr_new_le hc')
      · simp only [r'', α', Fin.snoc_castSucc] at hc' ⊢
        exact hr'_cont j' c hc'
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [r'', α', Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last]
        exact hβ_dist
      · have hsucc_eq : j'.castSucc.succ = j'.succ.castSucc := rfl
        rw [hsucc_eq]
        simp only [r'', α', Fin.snoc_castSucc]
        exact hr'_dist j'

private lemma norm_sub_le_sum_Ico {V : Type*} [SeminormedAddCommGroup V]
    {m : ℕ} (v : Fin (m + 1) → V) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ m) :
    ‖v ⟨b, Nat.lt_succ_of_le hb⟩ - v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩‖ ≤
      ∑ i ∈ Finset.Ico a b,
        if hi : i < m then ‖v (⟨i, hi⟩ : Fin m).succ - v (⟨i, hi⟩ : Fin m).castSucc‖ else 0 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp ha
    subst ha0
    simp
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab
      simp
    · have hab_le : a ≤ b := by omega
      have hb_lt : b < m := by omega
      rw [Finset.sum_Ico_succ_top hab_le, dite_eq_left hb_lt]
      have hsucc : (⟨b, hb_lt⟩ : Fin m).succ = ⟨b + 1, Nat.lt_succ_of_le hb⟩ := rfl
      have hcast : (⟨b, hb_lt⟩ : Fin m).castSucc = ⟨b, Nat.lt_succ_of_le hb_lt.le⟩ := rfl
      rw [hsucc, hcast]
      calc ‖v ⟨b + 1, Nat.lt_succ_of_le hb⟩ - v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩‖
          = ‖(v ⟨b, Nat.lt_succ_of_le hb_lt.le⟩ - v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩) +
              (v ⟨b + 1, Nat.lt_succ_of_le hb⟩ - v ⟨b, Nat.lt_succ_of_le hb_lt.le⟩)‖ := by
            congr 1
            abel
        _ ≤ ‖v ⟨b, Nat.lt_succ_of_le hb_lt.le⟩ - v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩‖ +
              ‖v ⟨b + 1, Nat.lt_succ_of_le hb⟩ - v ⟨b, Nat.lt_succ_of_le hb_lt.le⟩‖ :=
            norm_add_le _ _
        _ ≤ _ := by
            gcongr
            exact ih hab_le hb_lt.le

/-- **Density of $\mathscr{U}_d$ in $\mathscr{U}$ (Step 3 of `main.tex`).** For every integer
$d \ge 2$, the set $\{ h \in \mathscr{U} \mid \mathrm{HasDistinctTopCriticalFiber}\, h\, d \}$ is
dense in $\mathscr{U}$ for the strong Whitney $C^\infty$-topology. -/
theorem dense_U_d [T2Space N] [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    {d : ℕ} (hd : 2 ≤ d) :
    ∀ W : Set C^∞⟮IN, N; IP, P⟯,
      @IsOpen _ Manifold.whitneyCInfTopology W → (W ∩ D.openU).Nonempty →
      ∃ h ∈ W ∩ D.openU, Manifold.HasDistinctTopCriticalFiber (h : N → P) d := by
  let _ := Manifold.whitneyCInfTopology (IM := IN) (IN := IP) (M := N) (N := P)
  intro W hW ⟨g, hgW, hgU⟩
  have hWU_open : IsOpen (W ∩ D.openU) := hW.inter D.isOpen_openU
  obtain ⟨k, O', hO', hgO', hO'_sub⟩ :=
    Manifold.mem_nhds_whitneyCInf_iff.mp (hWU_open.mem_nhds ⟨hgW, hgU⟩)
  obtain ⟨hgV, q', hq'_prop, hq'_dense⟩ := D.lemma_3_1 hgU
  obtain ⟨α, r', hα_inj, hr'_pos, hr'_anti, hr'_cont, hr'_dist⟩ :=
    D.lemma_3_3 hgV hO' hgO' hq'_dense hd (d - 1)
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  let v : Fin (d - 1 + 1) → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun i ↦
    D.ψ ⟨g (q' (α i)), hgV _⟩
  let c : Fin (d - 1) → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun i ↦
    v (Fin.last (d - 1)) - v i.castSucc
  let hFun : N → P := fun y ↦
    (D.ψ.symm (D.ψ ⟨g y, hgV y⟩ + ∑ i : Fin (d - 1), D.ρ (α i.castSucc) y • c i) : P)
  have hh_smooth : ContMDiff IN IP ∞ hFun := by
    have hg_sub : ContMDiff IN IP ∞ (fun y : N ↦ (⟨g y, hgV y⟩ : D.V)) :=
      (ContMDiff.subtypeVal_comp_iff D.V _).mp g.contMDiff
    have hψg := D.ψ.contMDiff.comp hg_sub
    have hsum : ContMDiff IN 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
        (fun y : N ↦ ∑ i : Fin (d - 1), D.ρ (α i.castSucc) y • c i) :=
      ContMDiff.sum fun i _ ↦ (D.hρ_smooth (α i.castSucc)).smul contMDiff_const
    exact contMDiff_subtype_val.comp (D.ψ.symm.contMDiff.comp (hψg.add hsum))
  let h : C^∞⟮IN, N; IP, P⟯ := Manifold.contMDiffMapMk IN IP hFun hh_smooth
  have hc_ball : ∀ j : Fin (d - 1),
      c j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (r' j) := by
    intro j
    rw [Metric.mem_ball, dist_zero_right]
    have htele : ‖c j‖ ≤ ∑ i ∈ Finset.Ico j.1 (d - 1),
        if hi : i < d - 1 then ‖v (⟨i, hi⟩ : Fin (d - 1)).succ - v (⟨i, hi⟩ : Fin (d - 1)).castSucc‖
        else 0 :=
      norm_sub_le_sum_Ico v (Nat.le_of_lt j.2) le_rfl
    have hsum_lt : (∑ i ∈ Finset.Ico j.1 (d - 1),
        if hi : i < d - 1 then ‖v (⟨i, hi⟩ : Fin (d - 1)).succ - v (⟨i, hi⟩ : Fin (d - 1)).castSucc‖
        else 0) <
        ∑ _i ∈ Finset.Ico j.1 (d - 1), (r' j / ((d : ℝ) - 1)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr j.2) fun i hi ↦ ?_
      have hi_mem := Finset.mem_Ico.mp hi
      rw [dite_eq_left hi_mem.2]
      have hdist := hr'_dist ⟨i, hi_mem.2⟩
      have hr_le : r' ⟨i, hi_mem.2⟩ ≤ r' j := by
        rcases lt_or_eq_of_le (show j ≤ ⟨i, hi_mem.2⟩ from hi_mem.1) with hlt | heq
        · exact (hr'_anti j ⟨i, hi_mem.2⟩ hlt).le
        · exact le_of_eq (congrArg r' heq.symm)
      exact hdist.trans_le (div_le_div_of_nonneg_right hr_le hd_pos.le)
    have hsum_eval : ∑ _i ∈ Finset.Ico j.1 (d - 1), (r' j / ((d : ℝ) - 1)) ≤ r' j := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard_le : ((d - 1 - j.1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
        have h1 : d - 1 - j.1 ≤ d - 1 := Nat.sub_le _ _
        have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
        exact (Nat.cast_le.mpr h1).trans_eq h2
      have hmul := mul_le_mul_of_nonneg_right hcard_le (div_pos (hr'_pos j) hd_pos).le
      rwa [mul_div_cancel₀ _ hd_pos.ne'] at hmul
    exact htele.trans_lt (hsum_lt.trans_le hsum_eval)
  have hh_O' : h ∈ Manifold.jetBasicOpen IN IP k O' := by
    intro y
    by_cases hy_supp : ∃ j : Fin (d - 1), y ∈ tsupport (D.ρ (α j.castSucc))
    · obtain ⟨j, hyj⟩ := hy_supp
      let W_loc : Set N := ⋂ i ∈ (Finset.univ.erase j : Finset (Fin (d - 1))),
        (tsupport (D.ρ (α i.castSucc)))ᶜ
      have hW_open : IsOpen W_loc :=
        isOpen_biInter_finset fun _ _ ↦ (isClosed_tsupport _).isOpen_compl
      have hy_W : y ∈ W_loc := Set.mem_iInter₂.mpr fun i hi hyi ↦ by
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        have hα_ne : α i.castSucc ≠ α j.castSucc :=
          fun hEq ↦ hne (Fin.castSucc_injective _ (hα_inj hEq))
        exact Set.disjoint_left.mp (D.tsupport_rho_disjoint hα_ne) hyi hyj
      have hev : (h : N → P) =ᶠ[𝓝 y] D.perturbation g hgV (α j.castSucc) (c j) := by
        filter_upwards [hW_open.mem_nhds hy_W] with z hz
        change (D.ψ.symm (D.ψ ⟨g z, hgV z⟩ + ∑ i : Fin (d - 1), D.ρ (α i.castSucc) z • c i) : P) =
          (D.ψ.symm (D.ψ ⟨g z, hgV z⟩ + D.ρ (α j.castSucc) z • c j) : P)
        have hsum_single : ∑ i : Fin (d - 1), D.ρ (α i.castSucc) z • c i =
            D.ρ (α j.castSucc) z • c j := by
          rw [Finset.sum_eq_single j]
          · intro i _ hij
            have hnot : z ∉ tsupport (D.ρ (α i.castSucc)) :=
              Set.mem_iInter₂.mp hz i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j))
        rw [hsum_single]
      rw [Manifold.jetExt_eq_of_eventuallyEq hev]
      exact hr'_cont j (c j) (hc_ball j) y
    · let W_loc : Set N := ⋂ i : Fin (d - 1), (tsupport (D.ρ (α i.castSucc)))ᶜ
      have hW_open : IsOpen W_loc :=
        isOpen_iInter_of_finite fun _ ↦ (isClosed_tsupport _).isOpen_compl
      have hy_W : y ∈ W_loc := Set.mem_iInter.mpr fun i hyi ↦ hy_supp ⟨i, hyi⟩
      have hev : (h : N → P) =ᶠ[𝓝 y] g := by
        filter_upwards [hW_open.mem_nhds hy_W] with z hz
        change (D.ψ.symm (D.ψ ⟨g z, hgV z⟩ + ∑ i : Fin (d - 1), D.ρ (α i.castSucc) z • c i) : P) =
          g z
        have hsum0 : ∑ i : Fin (d - 1), D.ρ (α i.castSucc) z • c i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [image_eq_zero_of_notMem_tsupport (Set.mem_iInter.mp hz i), zero_smul]
        rw [hsum0, add_zero, D.ψ.symm_apply_apply]
      rw [Manifold.jetExt_eq_of_eventuallyEq hev]
      exact hgO' y
  refine ⟨h, hO'_sub hh_O', ?_⟩
  let y_common : P := g (q' (α (Fin.last (d - 1))))
  let pts : Fin d → N := fun i ↦ q' (α (Fin.cast hd_eq.symm i))
  have hpts_inj : Function.Injective pts := fun i₁ i₂ hEq ↦ by
    have hmem1 : pts i₁ ∈ D.U (α (Fin.cast hd_eq.symm i₁)) :=
      D.U'_sub_U _ (hq'_prop _).1
    have hmem2 : pts i₁ ∈ D.U (α (Fin.cast hd_eq.symm i₂)) :=
      hEq ▸ D.U'_sub_U _ (hq'_prop _).1
    have hα_eq := D.eq_of_mem_U_of_mem_U hmem1 hmem2
    exact Fin.cast_injective hd_eq.symm (hα_inj hα_eq)
  rw [Manifold.hasDistinctTopCriticalFiber_def]
  refine ⟨y_common, pts, hpts_inj, fun i ↦ ?_⟩
  change Manifold.IsTopologicallyCriticalPoint (h : N → P) (q' (α (Fin.cast hd_eq.symm i))) ∧
    h (q' (α (Fin.cast hd_eq.symm i))) = y_common
  generalize Fin.cast hd_eq.symm i = idx_i
  refine Fin.lastCases ?_ (fun j ↦ ?_) idx_i
  · have hW_open : IsOpen (⋂ l : Fin (d - 1), (tsupport (D.ρ (α l.castSucc)))ᶜ) :=
      isOpen_iInter_of_finite fun _ ↦ (isClosed_tsupport _).isOpen_compl
    have hq_mem : q' (α (Fin.last (d - 1))) ∈
        ⋂ l : Fin (d - 1), (tsupport (D.ρ (α l.castSucc)))ᶜ :=
      Set.mem_iInter.mpr fun l hl ↦ by
        have hU_last : q' (α (Fin.last (d - 1))) ∈ D.U (α (Fin.last (d - 1))) :=
          D.U'_sub_U _ (hq'_prop _).1
        have hU_l : q' (α (Fin.last (d - 1))) ∈ D.U (α l.castSucc) := D.hρ_tsupport _ hl
        have hEq := hα_inj (D.eq_of_mem_U_of_mem_U hU_l hU_last)
        exact Fin.castSucc_ne_last l hEq
    have hev : (h : N → P) =ᶠ[𝓝 (q' (α (Fin.last (d - 1))))] g := by
      filter_upwards [hW_open.mem_nhds hq_mem] with z hz
      change (D.ψ.symm (D.ψ ⟨g z, hgV z⟩ + ∑ l : Fin (d - 1), D.ρ (α l.castSucc) z • c l) : P) =
        g z
      have hsum0 : ∑ l : Fin (d - 1), D.ρ (α l.castSucc) z • c l = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [image_eq_zero_of_notMem_tsupport (Set.mem_iInter.mp hz l), zero_smul]
      rw [hsum0, add_zero, D.ψ.symm_apply_apply]
    exact ⟨((hq'_prop (α (Fin.last (d - 1)))).2).congr_of_eventuallyEq hev.symm, hev.self_of_nhds⟩
  · let shiftV : D.V ≃ₜ D.V :=
      (D.ψ.toHomeomorph.trans (Homeomorph.addRight (c j))).trans D.ψ.toHomeomorph.symm
    let W_loc : Set N :=
      D.U' (α j.castSucc) ∩
        ⋂ l ∈ (Finset.univ.erase j : Finset (Fin (d - 1))),
          (tsupport (D.ρ (α l.castSucc)))ᶜ
    have hW_open : IsOpen W_loc :=
      (D.hU'_open _).inter (isOpen_biInter_finset fun _ _ ↦ (isClosed_tsupport _).isOpen_compl)
    have hq_W : q' (α j.castSucc) ∈ W_loc := by
      refine ⟨(hq'_prop _).1, Set.mem_iInter₂.mpr fun l hl hsup ↦ ?_⟩
      have hne : l ≠ j := (Finset.mem_erase.mp hl).1
      have hU_j : q' (α j.castSucc) ∈ D.U (α j.castSucc) := D.U'_sub_U _ (hq'_prop _).1
      have hU_l : q' (α j.castSucc) ∈ D.U (α l.castSucc) := D.hρ_tsupport _ hsup
      exact hne (Fin.castSucc_injective _ (hα_inj (D.eq_of_mem_U_of_mem_U hU_l hU_j)))
    let g_shift : N → P := fun z ↦ (shiftV ⟨g z, hgV z⟩ : P)
    have hev : (h : N → P) =ᶠ[𝓝 (q' (α j.castSucc))] g_shift := by
      filter_upwards [hW_open.mem_nhds hq_W] with z hz
      change (D.ψ.symm (D.ψ ⟨g z, hgV z⟩ + ∑ l : Fin (d - 1), D.ρ (α l.castSucc) z • c l) : P) =
        (D.ψ.symm (D.ψ ⟨g z, hgV z⟩ + c j) : P)
      have hsum_single : ∑ l : Fin (d - 1), D.ρ (α l.castSucc) z • c l = c j := by
        rw [Finset.sum_eq_single j]
        · rw [D.rho_eq_one_on_closure_U' _ (subset_closure hz.1), one_smul]
        · intro l _ hlj
          have hnot : z ∉ tsupport (D.ρ (α l.castSucc)) :=
            Set.mem_iInter₂.mp hz.2 l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j))
      rw [hsum_single]
    have hcrit_shift : Manifold.IsTopologicallyCriticalPoint g_shift (q' (α j.castSucc)) := by
      have hg_sub : Manifold.IsTopologicallyCriticalPoint
          (fun z : N ↦ (⟨g z, hgV z⟩ : D.V)) (q' (α j.castSucc)) :=
        (D.V.isOpen.isOpenEmbedding_subtypeVal.isTopologicallyCriticalPoint_comp_iff
          (f := fun z : N ↦ (⟨g z, hgV z⟩ : D.V))).mp (hq'_prop (α j.castSucc)).2
      exact (D.V.isOpen.isOpenEmbedding_subtypeVal.isTopologicallyCriticalPoint_comp_iff
        (f := fun z : N ↦ shiftV ⟨g z, hgV z⟩)).mpr
        ((shiftV.isTopologicallyCriticalPoint_comp_iff (fun z : N ↦ (⟨g z, hgV z⟩ : D.V))
          (q' (α j.castSucc))).mpr hg_sub)
    refine ⟨hcrit_shift.congr_of_eventuallyEq hev.symm, ?_⟩
    rw [hev.self_of_nhds]
    change (D.ψ.symm (D.ψ ⟨g (q' (α j.castSucc)), hgV _⟩ + c j) : P) = y_common
    simp only [c, v, add_sub_cancel, D.ψ.symm_apply_apply, y_common]

end Step3

end ExhaustionBumpFamily

end Papers.arxiv_2301_01553
