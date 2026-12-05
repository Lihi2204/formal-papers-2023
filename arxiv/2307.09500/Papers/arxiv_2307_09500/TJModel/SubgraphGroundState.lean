module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Papers.arxiv_2307_09500.SingleSubgraph.GroundState
public import Papers.arxiv_2307_09500.TJModel.Symmetry

/-!
# Single-Subgraph `SU(N)` `t`-`J` Ground State (Corollary 1) and Inline Sign Erratum

This module formalizes Corollary 1 of Section IV of Kim and Katsura
(`arXiv:2307.09500v1`) and records a compiling genuine-carrier counterexample for the inline sign
omission in the definition of `\hat K_{ijk}` on line 357 of
`main.tex`:

1. **Flavor-balanced `t`-`J` Perron–Frobenius analysis**: proves invariance of
   `FlavorBalancedSubspace` under `tjOp G params`, establishes the Metzler and
   block-irreducibility properties of `-tjBalancedMatrix` under `SatisfiesConnectivityCondition`,
   and proves that the unique `FlavorBalancedSubspace` ground state is a strictly positive
   superposition of `flavorSingletState e i`.
2. **Global `SU(N)` lift across `SingleHoleSubspace` (Corollary 1)**: using
   `flavorRaiseLower_comm_tjOp_singleHole` and flavor-count sector induction, proves
   `tjModel_subgraph_ground_state`.
3. **Source erratum witness**: `inline_K_sign_omission_counterexample` demonstrates that omitting
   the leading minus sign in `\hat K_{ijk}` flips the off-diagonal sign in Eq. (18) to `+K/2 > 0`.

## Main declarations

* `tjOp_mem_flavorBalancedSubspace`, `tjBalancedMatrix`, `neg_tjBalancedMatrix_isMetzler`,
  `neg_tjBalancedMatrix_isBlockIrreducible`, `tjBalancedGroundEnergy`: flavor-balanced `t`-`J`
  Hamiltonian matrix and spectral bound.
* `tjModel_subgraph_ground_state`: Section IV Corollary 1 across `SingleHoleSubspace`.
* `inline_K_sign_omission_counterexample`: `K_3` (`N = 2`) counterexample to the line 357 sign
  omission in `main.tex`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (16)–(18), Corollary 1, lines 362–394).

## Formalization Notes

* Line 357 of `main.tex` omits the leading minus sign in the inline
  definition `\hat K_{ijk} \equiv K_{ijk} \sum_{1 \le a < b \le N} \hat \Delta_{jk}^{ab\dagger}
  \hat \Delta_{ij}^{ab}`, whereas Eq. (16) (line 347) and Eq. (18) (line 390) include the minus
  sign `-K_{ijk}`. `inline_K_sign_omission_counterexample` exhibits this discrepancy on `K_3`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section SubgraphTJGroundState

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

private def tjFlavorCounts (S : Finset (V ×ₗ Fin N)) (a : Fin N) : ℕ :=
  by classical exact (S.filter (fun p ↦ (ofLex p).2 = a)).card

private noncomputable def TJFlavorSectorSubspace (n : Fin N → ℕ) :
    Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ
    {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleHoleConfig S ∧ tjFlavorCounts S = n)}

omit [Fintype V] in
private lemma tjSum_flavorCounts (S : Finset (V ×ₗ Fin N)) :
    ∑ a : Fin N, tjFlavorCounts S a = S.card := by
  classical
  simp only [tjFlavorCounts]; rw [← Finset.card_biUnion]
  · congr 1; ext p; simp
  · exact fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun _ hpa hpb ↦ by
      simp only [Finset.mem_filter] at hpa hpb; exact hab (hpa.2.symm.trans hpb.2)

private lemma tjSpan_mem_eq_zero {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {P : Finset (V ×ₗ Fin N) → Prop} (f : FockSpace V N →ₗ[ℝ] M) {φ : FockSpace V N}
    (hφ : φ ∈ Submodule.span ℝ {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : P S)})
    (hf : ∀ S, P S → f (fockBasis S) = 0) : f φ = 0 :=
  Submodule.span_induction (by rintro _ ⟨S, hS, rfl⟩; exact hf S hS) (map_zero f)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hφ

private lemma fockInner_eq_zero_of_tjFlavorSectorSubspace {n m : Fin N → ℕ} (hnm : n ≠ m)
    {φ χ : FockSpace V N} (hφ : φ ∈ TJFlavorSectorSubspace n)
    (hχ : χ ∈ TJFlavorSectorSubspace m) :
    fockInner φ χ = 0 :=
  tjSpan_mem_eq_zero ⟨⟨fun a ↦ fockInner a χ, fun a b ↦ fockInner_add_left a b χ⟩,
    fun r a ↦ fockInner_smul_left r a χ⟩ hφ fun S ⟨_, hS⟩ ↦
    tjSpan_mem_eq_zero ⟨⟨fun b ↦ fockInner (fockBasis S) b, fockInner_add_right _⟩,
      fun r b ↦ fockInner_smul_right r _ b⟩ hχ fun T ⟨_, hT⟩ ↦ by
      change fockInner (fockBasis S) (fockBasis T) = 0
      rw [fockInner_fockBasis, ite_eq_right (fun h : S = T ↦ hnm (hS ▸ h ▸ hT))]

private lemma tjCard_filter_insert_erase {α : Type*} [DecidableEq α] {S : Finset α}
    {x y : α} (hy : y ∈ S) (hx : x ∉ S.erase y) (P : α → Prop) [DecidablePred P] :
    (P x → P y → ((insert x (S.erase y)).filter P).card = (S.filter P).card) ∧
    (¬ P x → ¬ P y → ((insert x (S.erase y)).filter P).card = (S.filter P).card) := by
  have hx_er : x ∉ (S.erase y).filter P := fun h ↦ hx (Finset.mem_filter.mp h).1
  exact ⟨fun hx h ↦ by rw [Finset.filter_insert, ite_eq_left hx, Finset.card_insert_of_notMem hx_er,
      Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hy, h⟩)],
    fun hx h ↦ by rw [Finset.filter_insert, ite_eq_right hx, Finset.filter_erase,
      Finset.erase_eq_of_notMem fun hmem ↦ h (Finset.mem_filter.mp hmem).2]⟩

private lemma tjFlavorCounts_hop (c : SingleHoleState V N) {u w : V}
    (hu : c.occ u ≠ none) (hw : c.hole = w) :
    tjFlavorCounts (c.hop hu hw).toModeSet = tjFlavorCounts c.toModeSet := by
  classical
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hu
  rw [show (c.hop hu hw).toModeSet = insert (modeIdx w b) (c.toModeSet.erase (modeIdx u b)) by
    simpa using SingleHoleState.toModeSet_hop c hb hw]
  have hwb : modeIdx w b ∉ c.toModeSet.erase (modeIdx u b) := fun h ↦ by
    have hm : c.occ w = some b := (SingleHoleState.mem_toModeSet _ _).mp (Finset.mem_of_mem_erase h)
    rw [← hw, c.occ_hole] at hm; cases hm
  ext a; simp only [tjFlavorCounts]
  have hc := tjCard_filter_insert_erase ((SingleHoleState.mem_toModeSet _ _).mpr hb) hwb
    (fun p ↦ (ofLex p).2 = a)
  exact if hba : b = a then by convert hc.1 hba hba else by convert hc.2 hba hba

private lemma tjFlavorCounts_swapSites (c : SingleHoleState V N) (u w : V) :
    tjFlavorCounts (c.swapSites u w).toModeSet = tjFlavorCounts c.toModeSet := by
  classical
  ext a
  simp only [tjFlavorCounts]
  refine Finset.card_bij (fun p _ ↦ toLex (Equiv.swap u w (ofLex p).1, (ofLex p).2))
    (fun p hp ↦ ?_) (fun p q _ _ heq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet,
      SingleHoleState.occ_swapSites] at hp ⊢
    exact ⟨by simpa using hp.1, hp.2⟩
  · have h1 := Prod.ext_iff.mp (ofLex_inj.mp heq)
    exact ofLex_inj.mp (Prod.ext ((Equiv.swap u w).injective h1.1) h1.2)
  · simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet] at hp
    refine ⟨toLex (Equiv.swap u w (ofLex p).1, (ofLex p).2), Finset.mem_filter.mpr
      ⟨(SingleHoleState.mem_toModeSet _ _).mpr (by simp [hp.1]), hp.2⟩,
      ofLex_inj.mp (Prod.ext (Equiv.swap_apply_self u w _) rfl)⟩

omit [Fintype V] [LinearOrder V] in
private lemma isFlavorBalanced_of_tjFlavorCounts {S : Finset (V ×ₗ Fin N)}
    (h : tjFlavorCounts S = fun _ : Fin N ↦ 1) : IsFlavorBalancedConfig S :=
  (isFlavorBalancedConfig_iff (S := S)).mpr fun a ↦ congrFun h a

private lemma heisenbergBondOp_signedPermState_perm (e : Fin (N + 1) ≃o V) (J : ℝ)
    {i₀ j₀ : Fin (N + 1)} (hij : i₀ ≠ j₀) (τ : Equiv.Perm (Fin (N + 1))) :
    heisenbergBondOp J (e i₀) (e j₀) (signedPermState e id τ) =
      if τ i₀ = 0 ∨ τ j₀ = 0 then 0
      else ((-J / 2) • signedPermState e id (τ * Equiv.swap i₀ j₀) +
        (-J / 2) • signedPermState e id τ) := by
  have heij : e i₀ ≠ e j₀ := fun h ↦ hij (e.injective h)
  let c := permSingleHoleState e id τ
  have hhole : c.hole = e (τ.symm 0) := permSingleHoleState_hole e id τ
  have hzero_iff : c.hole = e i₀ ∨ c.hole = e j₀ ↔ τ i₀ = 0 ∨ τ j₀ = 0 := by
    simp only [hhole, e.injective.eq_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ((Equiv.symm_apply_eq τ).mp h1).symm)
        (fun h2 ↦ Or.inr ((Equiv.symm_apply_eq τ).mp h2).symm),
      fun h ↦ h.elim (fun h1 ↦ Or.inl ((Equiv.symm_apply_eq τ).mpr h1.symm))
        (fun h2 ↦ Or.inr ((Equiv.symm_apply_eq τ).mpr h2.symm))⟩
  rw [signedPermState_def, map_smul, heisenbergBondOp_fockBasis_singleHole J heij c]
  by_cases h0 : τ i₀ = 0 ∨ τ j₀ = 0
  · rw [ite_eq_left (hzero_iff.mpr h0), ite_eq_left h0, smul_zero]
  · rw [ite_eq_right (fun h ↦ h0 (hzero_iff.mp h)), ite_eq_right h0]
    have hsw_eq : (c.swapSites (e i₀) (e j₀)).toModeSet =
        (permSingleHoleState e id (τ * Equiv.swap i₀ j₀)).toModeSet := by
      refine congr_arg SingleHoleState.toModeSet (SingleHoleState.ext (funext fun v ↦ ?_))
      simp only [c, SingleHoleState.occ_swapSites, permSingleHoleState_occ, Equiv.Perm.mul_apply]
      congr 2; rw [e.symm_apply_eq]
      by_cases hvi : v = e i₀
      · subst hvi; simp [e.symm_apply_apply]
      · by_cases hvj : v = e j₀
        · subst hvj; simp [e.symm_apply_apply]
        · have h1 : e.symm v ≠ i₀ := fun h ↦ hvi (by rw [← h, e.apply_symm_apply])
          have h2 : e.symm v ≠ j₀ := fun h ↦ hvj (by rw [← h, e.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne hvi hvj, Equiv.swap_apply_of_ne_of_ne h1 h2,
            e.apply_symm_apply]
    have hsymm_eq : (τ * Equiv.swap i₀ j₀).symm 0 = τ.symm 0 := by
      have hτ0_ne_i : τ.symm 0 ≠ i₀ := fun h ↦ h0 (Or.inl (by rw [← h, τ.apply_symm_apply]))
      have hτ0_ne_j : τ.symm 0 ≠ j₀ := fun h ↦ h0 (Or.inr (by rw [← h, τ.apply_symm_apply]))
      rw [Equiv.symm_apply_eq]; simp [Equiv.swap_apply_of_ne_of_ne hτ0_ne_i hτ0_ne_j]
    have hpf : permSignFactor (τ * Equiv.swap i₀ j₀) = - permSignFactor τ := by
      rw [permSignFactor_def, permSignFactor_def, hsymm_eq, map_mul,
        Equiv.Perm.sign_swap hij, mul_neg_one, Units.val_neg, Int.cast_neg]
      ring
    rw [hsw_eq, signedPermState_def, hpf]
    simp only [smul_sub, smul_smul]
    have hc1 : (-J / 2) * -permSignFactor τ = permSignFactor τ * (1 / 2 * J) := by ring
    have hc2 : (-J / 2) * permSignFactor τ = -(permSignFactor τ * (1 / 2 * J)) := by ring
    rw [hc1, hc2, neg_smul, sub_eq_add_neg]

/-- `tjOp G params` leaves `FlavorBalancedSubspace` invariant. -/
theorem tjOp_mem_flavorBalancedSubspace (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) {ψ : FockSpace V N}
    (hψ : ψ ∈ FlavorBalancedSubspace (V := V) (N := N)) :
    tjOp G params ψ ∈ FlavorBalancedSubspace (V := V) (N := N) := by
  rw [tjOp_def, LinearMap.add_apply, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (hubbardOp_mem_flavorBalancedSubspace G params.toHubbardParams e hψ) ?_) ?_
  · rw [flavorBalancedSubspace_eq_span_signedPermState e] at hψ ⊢
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
    rintro _ ⟨τ, rfl⟩
    rw [totalHeisenbergOp_def, LinearMap.smul_apply]
    simp only [LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
    split_ifs with hadj
    · have hij : e.symm i ≠ e.symm j := fun h ↦ G.ne_of_adj hadj (e.symm.injective h)
      have hact := heisenbergBondOp_signedPermState_perm e (params.J i j) hij τ
      rw [e.apply_symm_apply, e.apply_symm_apply] at hact
      rw [hact]; split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · exact Submodule.zero_mem _
  · rw [flavorBalancedSubspace_eq_span_signedPermState e] at hψ ⊢
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
    rintro _ ⟨τ, rfl⟩
    rw [totalSingletHoppingOp_def]
    simp only [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hw
    · have hij : e.symm i ≠ e.symm j := fun h ↦ G.ne_of_adj hw.1 (e.symm.injective h)
      have hjk : e.symm j ≠ e.symm k := fun h ↦ G.ne_of_adj hw.2.1 (e.symm.injective h)
      have hik : e.symm i ≠ e.symm k := fun h ↦ hw.2.2 (e.symm.injective h)
      by_cases htk : τ (e.symm k) = 0
      · obtain ⟨ma, hma⟩ := Fin.exists_succ_eq.mpr
          (show τ (e.symm i) ≠ 0 from fun h ↦ hik (τ.injective (h.trans htk.symm)))
        obtain ⟨mb, hmb⟩ := Fin.exists_succ_eq.mpr
          (show τ (e.symm j) ≠ 0 from fun h ↦ hjk (τ.injective (h.trans htk.symm)))
        have hab : ma ≠ mb := fun h ↦
          hij (τ.injective (hma.symm.trans (congr_arg Fin.succ h |>.trans hmb)))
        have hact := singletHoppingOp_signedPermState e id (params.K i j k) hij hjk hik τ htk
          hma.symm hmb.symm hab
        rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hact
        rw [hact]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      · have hne_hole : (permSingleHoleState e id τ).hole ≠ k := by
          rw [permSingleHoleState_hole]; intro h
          have h1 : τ.symm 0 = e.symm k := by
            have := congr_arg e.symm h; rwa [e.symm_apply_apply] at this
          exact htk ((Equiv.symm_apply_eq τ).mp h1).symm
        rw [signedPermState_def, map_smul,
          (singletHoppingOp_fockBasis_singleHole_span (params.K i j k) (G.ne_of_adj hw.1)
            (G.ne_of_adj hw.2.1) hw.2.2 (permSingleHoleState e id τ)).1 hne_hole, smul_zero]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

/-- Matrix of `tjOp G params` in the orthonormal signed permutation basis `{|σ⟩}` of
`FlavorBalancedSubspace`. -/
@[expose] noncomputable def tjBalancedMatrix (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) :
    Matrix (Equiv.Perm (Fin (N + 1))) (Equiv.Perm (Fin (N + 1))) ℝ :=
  Matrix.of fun σ τ ↦ fockInner (signedPermState e id σ) (tjOp G params (signedPermState e id τ))

/-- Evaluation of `tjBalancedMatrix`. -/
theorem tjBalancedMatrix_apply (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) (σ τ : Equiv.Perm (Fin (N + 1))) :
    tjBalancedMatrix G params e σ τ =
      fockInner (signedPermState e id σ) (tjOp G params (signedPermState e id τ)) := rfl

private lemma tjOp_sum_signedPermState (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) (w : Equiv.Perm (Fin (N + 1)) → ℝ) :
    tjOp G params (∑ τ : Equiv.Perm (Fin (N + 1)), w τ • signedPermState e id τ) =
      ∑ σ : Equiv.Perm (Fin (N + 1)),
        (tjBalancedMatrix G params e *ᵥ w) σ • signedPermState e id σ := by
  have hsingle : ∀ τ : Equiv.Perm (Fin (N + 1)),
      tjOp G params (signedPermState e id τ) =
        ∑ σ : Equiv.Perm (Fin (N + 1)),
          tjBalancedMatrix G params e σ τ • signedPermState e id σ := fun τ ↦ by
    have hmem := tjOp_mem_flavorBalancedSubspace G params e
      (signedPermState_mem_flavorBalancedSubspace e τ)
    rw [flavorBalancedSubspace_eq_span_signedPermState e,
      Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; rw [tjBalancedMatrix_apply, ← hc, fockInner_sum_right, Finset.sum_eq_single σ]
    · rw [fockInner_smul_right, signedPermState_inner e σ σ, ite_eq_left rfl, mul_one]
    · intro ρ _ hρ; rw [fockInner_smul_right, signedPermState_inner e σ ρ,
        ite_eq_right hρ.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ σ) hnot
  rw [map_sum]; simp_rw [map_smul, hsingle, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _

/-- Symmetry of `tjBalancedMatrix G params e`: `Hᵀ = H`. -/
theorem tjBalancedMatrix_transpose (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) :
    (tjBalancedMatrix G params e)ᵀ = tjBalancedMatrix G params e := by
  ext σ τ
  rw [Matrix.transpose_apply, tjBalancedMatrix_apply, tjBalancedMatrix_apply,
    fockInner_symm, fockInner_tjOp_symm]

private lemma tjBalancedMatrix_le_hubbardMatrix_of_ne (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) {σ τ : Equiv.Perm (Fin (N + 1))} (hne : σ ≠ τ) :
    tjBalancedMatrix G params e σ τ ≤
      flavorBalancedHamiltonianMatrix G params.toHubbardParams e σ τ := by
  rw [tjBalancedMatrix_apply, tjOp_def, LinearMap.add_apply, LinearMap.add_apply,
    fockInner_add_right, fockInner_add_right, ← flavorBalancedHamiltonianMatrix_apply]
  have hJ_nonpos :
      fockInner (signedPermState e id σ)
        (totalHeisenbergOp G params.J (signedPermState e id τ)) ≤ 0 := by
    rw [totalHeisenbergOp_def, LinearMap.smul_apply, fockInner_smul_right]
    simp only [LinearMap.sum_apply]
    rw [fockInner_sum_right]
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ ↦ ?_)
    rw [fockInner_sum_right]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    split_ifs with hadj
    · have hij : e.symm i ≠ e.symm j := fun h ↦ G.ne_of_adj hadj (e.symm.injective h)
      have hmat := fockInner_heisenbergBondOp_signedPermState e Function.injective_id
        (params.J i j) hij hne
      rw [e.apply_symm_apply, e.apply_symm_apply] at hmat
      rw [hmat]; split_ifs
      · have hJ0 := params.J_nonneg hadj; linarith
      · exact le_rfl
    · simp
  have hK_nonpos :
      fockInner (signedPermState e id σ)
        (totalSingletHoppingOp G params.K (signedPermState e id τ)) ≤ 0 := by
    rw [totalSingletHoppingOp_def]
    simp only [LinearMap.sum_apply]
    rw [fockInner_sum_right]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [fockInner_sum_right]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [fockInner_sum_right]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    split_ifs with hw
    · have hij : e.symm i ≠ e.symm j := fun h ↦ G.ne_of_adj hw.1 (e.symm.injective h)
      have hjk : e.symm j ≠ e.symm k := fun h ↦ G.ne_of_adj hw.2.1 (e.symm.injective h)
      have hik : e.symm i ≠ e.symm k := fun h ↦ hw.2.2 (e.symm.injective h)
      by_cases htk : τ (e.symm k) = 0
      · obtain ⟨ma, hma⟩ := Fin.exists_succ_eq.mpr
          (show τ (e.symm i) ≠ 0 from fun h ↦ hik (τ.injective (h.trans htk.symm)))
        obtain ⟨mb, hmb⟩ := Fin.exists_succ_eq.mpr
          (show τ (e.symm j) ≠ 0 from fun h ↦ hjk (τ.injective (h.trans htk.symm)))
        have hab : ma ≠ mb := fun h ↦
          hij (τ.injective (hma.symm.trans (congr_arg Fin.succ h |>.trans hmb)))
        have hmat := fockInner_singletHoppingOp_signedPermState e Function.injective_id
          (params.K i j k) hij hjk hik τ htk hma.symm hmb.symm hab σ
        rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hmat
        rw [hmat]; split_ifs
        · have hK0 := params.K_nonneg hw.1 hw.2.1 hw.2.2; linarith
        · exact le_rfl
      · have hne_hole : (permSingleHoleState e id τ).hole ≠ k := by
          rw [permSingleHoleState_hole]; intro h
          have h1 : τ.symm 0 = e.symm k := by
            have := congr_arg e.symm h; rwa [e.symm_apply_apply] at this
          exact htk ((Equiv.symm_apply_eq τ).mp h1).symm
        rw [signedPermState_def (σ := τ), map_smul,
          (singletHoppingOp_fockBasis_singleHole_span (params.K i j k) (G.ne_of_adj hw.1)
            (G.ne_of_adj hw.2.1) hw.2.2 (permSingleHoleState e id τ)).1 hne_hole,
          smul_zero, fockInner_zero_right]
    · simp
  linarith

/-- Negated `t`-`J` Hamiltonian matrix `-tjBalancedMatrix G params e` is Metzler. -/
theorem neg_tjBalancedMatrix_isMetzler (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) :
    (-tjBalancedMatrix G params e).IsMetzler := by
  intro σ τ hne
  have h1 := neg_flavorBalancedHamiltonianMatrix_isMetzler G params.toHubbardParams e σ τ hne
  have h2 := tjBalancedMatrix_le_hubbardMatrix_of_ne G params e hne
  simp only [Matrix.neg_apply] at h1 ⊢
  linarith

/-- Under `SatisfiesConnectivityCondition G e`, `-tjBalancedMatrix G params e` is
block-irreducible. -/
theorem neg_tjBalancedMatrix_isBlockIrreducible (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) (hconn : SatisfiesConnectivityCondition G e) :
    (-tjBalancedMatrix G params e).IsBlockIrreducible := by
  refine ⟨⟨1⟩, ?_⟩
  rintro ⟨s, ⟨τ₀, hτ₀⟩, hsne, hzero⟩
  have hin_s : ∀ σ : Equiv.Perm (Fin (N + 1)),
      Relation.ReflTransGen (HopStep G e) σ τ₀ → σ ∈ s := by
    intro σ hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact hτ₀
    | @head α β hstep _ ih =>
      by_contra hα
      rw [hopStep_def] at hstep
      obtain ⟨i, j, hij, hadj, hj, rfl⟩ := hstep
      have hne : (α * Equiv.swap i j) ≠ α := fun h ↦ by
        have hsw : Equiv.swap i j = 1 := mul_left_cancel (h.trans (mul_one α).symm)
        have happ := Equiv.congr_fun hsw i
        simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at happ; exact hij happ.symm
      have hhex : ∃ i' j' : Fin (N + 1), i' ≠ j' ∧ G.Adj (e i') (e j') ∧
          (α * Equiv.swap i j) j' = 0 ∧ α = α * Equiv.swap i j * Equiv.swap i' j' :=
        ⟨j, i, hij.symm, hadj.symm, by simp [hj],
          by rw [Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]⟩
      have hhub : 0 < (-flavorBalancedHamiltonianMatrix G params.toHubbardParams e)
          α (α * Equiv.swap i j) := by
        rw [Matrix.neg_apply,
          flavorBalancedHamiltonianMatrix_of_ne G params.toHubbardParams e hne.symm,
          ite_eq_left hhex, neg_neg]
        have h1 : (α * Equiv.swap i j).symm 0 = i := (Equiv.symm_apply_eq _).mpr (by simp [hj])
        have h2 : α.symm 0 = j := (Equiv.symm_apply_eq _).mpr hj.symm
        rw [h1, h2]; exact params.t_pos hadj.symm
      have hle := tjBalancedMatrix_le_hubbardMatrix_of_ne G params e hne.symm
      have hpos : 0 < (-tjBalancedMatrix G params e) α (α * Equiv.swap i j) := by
        simp only [Matrix.neg_apply] at hhub ⊢; linarith
      exact hpos.ne' (hzero α hα (α * Equiv.swap i j) ih)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Equiv.Perm (Fin (N + 1)), σ₀ ∉ s := by
    by_contra hall; push Not at hall; exact hsne (Finset.eq_univ_iff_forall.mpr hall)
  exact hσ₀ (hin_s σ₀ ((satisfiesConnectivityCondition_def G e).mp hconn σ₀ τ₀))

/-- Ground-state energy `E₀ = -spectralBound (-H_tJ,FB)` on `FlavorBalancedSubspace`. -/
@[expose] noncomputable def tjBalancedGroundEnergy (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) : ℝ :=
  -Matrix.spectralBound (-tjBalancedMatrix G params e)

/-- Definitional expansion of `tjBalancedGroundEnergy`. -/
theorem tjBalancedGroundEnergy_def (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) :
    tjBalancedGroundEnergy G params e = -Matrix.spectralBound (-tjBalancedMatrix G params e) := rfl

private lemma existsUnique_tjBalanced_ground_state (G : SimpleGraph V) (params : TJParams G)
    (e : Fin (N + 1) ≃o V) (hconn : SatisfiesConnectivityCondition G e) :
    ∃ A_sing : Fin (N + 1) → ℝ, (∀ i, 0 < A_sing i) ∧
      tjOp G params (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) =
        tjBalancedGroundEnergy G params e •
          (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) ∧
      (∀ φ ∈ FlavorBalancedSubspace (V := V) (N := N),
        tjBalancedGroundEnergy G params e * fockInner φ φ ≤ fockInner φ (tjOp G params φ)) ∧
      (∀ φ ∈ FlavorBalancedSubspace (V := V) (N := N),
        tjOp G params φ = tjBalancedGroundEnergy G params e • φ →
        ∃ c : ℝ, φ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) := by
  set H := tjBalancedMatrix G params e
  set M := -H
  have hM_metz := neg_tjBalancedMatrix_isMetzler G params e
  have hM_irr := neg_tjBalancedMatrix_isBlockIrreducible G params e hconn
  obtain ⟨_, _, A, hA_pos, hMA, _⟩ :=
    hM_metz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hM_irr
  have hHA : H *ᵥ A = tjBalancedGroundEnergy G params e • A := by
    have hneg : -(H *ᵥ A) = Matrix.spectralBound M • A := by simpa [M, Matrix.neg_mulVec] using hMA
    ext σ; have h1 := congrFun hneg σ
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, tjBalancedGroundEnergy_def] at h1 ⊢
    linarith
  have huniq : ∀ w : Equiv.Perm (Fin (N + 1)) → ℝ,
      H *ᵥ w = tjBalancedGroundEnergy G params e • w → ∃ c : ℝ, w = c • A := fun w hw ↦ by
    have hMw : M *ᵥ w = Matrix.spectralBound M • w := by
      ext σ; have h1 := congrFun hw σ
      simp only [M, Matrix.neg_mulVec, Pi.neg_apply, tjBalancedGroundEnergy_def,
        Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    exact hM_metz.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible hM_irr hA_pos hMA hMw
  have hsymm : Hᵀ = H := tjBalancedMatrix_transpose G params e
  have hM_symm : ∀ σ τ, M τ σ = M σ τ := fun σ τ ↦ by
    have h1 := congrFun (congrFun hsymm τ) σ
    simp only [Matrix.transpose_apply] at h1; simp [M, h1]
  have hrayleigh : ∀ w : Equiv.Perm (Fin (N + 1)) → ℝ,
      tjBalancedGroundEnergy G params e * (dotProduct w w) ≤ dotProduct w (H *ᵥ w) := fun w ↦ by
    let u : Equiv.Perm (Fin (N + 1)) → ℝ := fun σ ↦ w σ / A σ
    have hw_eq : ∀ σ, w σ = u σ * A σ := fun σ ↦ (div_mul_cancel₀ (w σ) (hA_pos σ).ne').symm
    have hs_diag : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        (M σ τ * A τ) * (u σ ^ 2 * A σ)) =
        (-tjBalancedGroundEnergy G params e) * dotProduct w w := by
      have hrow : ∀ σ : Equiv.Perm (Fin (N + 1)),
          (∑ τ : Equiv.Perm (Fin (N + 1)), (M σ τ * A τ) * (u σ ^ 2 * A σ)) =
            (-tjBalancedGroundEnergy G params e) * (w σ * w σ) := fun σ ↦ by
        rw [← Finset.sum_mul]
        have hMσ : ∑ τ, M σ τ * A τ = (-tjBalancedGroundEnergy G params e) * A σ := by
          simpa [M, Matrix.mulVec, dotProduct, tjBalancedGroundEnergy_def] using congrFun hMA σ
        rw [hMσ]; have h1 : (u σ * A σ) ^ 2 = w σ ^ 2 := by rw [← hw_eq σ]
        calc
          -tjBalancedGroundEnergy G params e * A σ * (u σ ^ 2 * A σ)
              = -tjBalancedGroundEnergy G params e * (u σ * A σ) ^ 2 := by ring
          _ = -tjBalancedGroundEnergy G params e * (w σ * w σ) := by rw [h1]; ring
      simp_rw [hrow, ← Finset.mul_sum, dotProduct]
    have hquad : ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        M σ τ * A σ * A τ * (u σ - u τ) ^ 2 =
        2 * (dotProduct w (H *ᵥ w) - tjBalancedGroundEnergy G params e * dotProduct w w) := by
      have hexp : ∀ σ τ : Equiv.Perm (Fin (N + 1)),
          M σ τ * A σ * A τ * (u σ - u τ) ^ 2 =
            (M σ τ * A τ) * (u σ ^ 2 * A σ) + (M τ σ * A σ) * (u τ ^ 2 * A τ) -
              2 * (w σ * M σ τ * w τ) := fun σ τ ↦ by
        rw [hM_symm, ← (hw_eq σ).symm, ← (hw_eq τ).symm]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs2 : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
          (M τ σ * A σ) * (u τ ^ 2 * A τ)) =
          (-tjBalancedGroundEnergy G params e) * dotProduct w w := by
        rw [Finset.sum_comm]; exact hs_diag
      have hs3 : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
          2 * (w σ * M σ τ * w τ)) = - (2 * dotProduct w (H *ᵥ w)) := by
        have hrow : ∀ σ : Equiv.Perm (Fin (N + 1)),
            (∑ τ : Equiv.Perm (Fin (N + 1)), 2 * (w σ * M σ τ * w τ)) =
              - (2 * (w σ * (H *ᵥ w) σ)) := fun σ ↦ by
          simp only [M, Matrix.neg_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
        simp_rw [hrow, Finset.sum_neg_distrib, ← Finset.mul_sum, dotProduct]
      rw [hs_diag, hs2, hs3]; ring
    have hnonneg : 0 ≤ ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        M σ τ * A σ * A τ * (u σ - u τ) ^ 2 := by
      refine Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ ?_
      by_cases hστ : σ = τ
      · subst hστ; simp [sub_self]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hM_metz σ τ hστ) (hA_pos σ).le)
          (hA_pos τ).le) (sq_nonneg _)
    linarith
  let Ψ₀ : FockSpace V N := ∑ σ : Equiv.Perm (Fin (N + 1)), A σ • signedPermState e id σ
  have hHΨ₀ : tjOp G params Ψ₀ = tjBalancedGroundEnergy G params e • Ψ₀ := by
    simp only [Ψ₀]; rw [tjOp_sum_signedPermState, hHA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [smul_smul]
  have hcoeff (w : Equiv.Perm (Fin (N + 1)) → ℝ)
      (hw : tjOp G params (∑ τ, w τ • signedPermState e id τ) =
        tjBalancedGroundEnergy G params e • ∑ τ, w τ • signedPermState e id τ) :
      ∃ c : ℝ, w = c • A := by
    rw [tjOp_sum_signedPermState, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hw
    simp_rw [smul_smul, ← sub_smul] at hw
    exact huniq w (funext fun τ ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
      (linearIndependent_signedPermState e) _ hw τ))
  have hperm_sq (π : Equiv.Perm (Fin N)) :
      (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign π : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hinv (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin (N + 1))) :
      A (extendPerm0 π * σ) = A σ := by
    have hperm_Ψ₀ : flavorPermOp π Ψ₀ = ∑ τ : Equiv.Perm (Fin (N + 1)),
        ((Equiv.Perm.sign π : ℝ) * A ((extendPerm0 π)⁻¹ * τ)) • signedPermState e id τ := by
      simp only [Ψ₀, map_sum, map_smul, flavorPermOp_signedPermState, smul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft (extendPerm0 π)) _ _ fun ρ ↦ by
        simp [Equiv.coe_mulLeft, mul_comm]
    have hΨ₀_mem : Ψ₀ ∈ SingleHoleSubspace (V := V) (N := N) :=
      flavorBalancedSubspace_le_singleHoleSubspace (Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (signedPermState_mem_flavorBalancedSubspace e σ))
    have hH_perm : tjOp G params (flavorPermOp π Ψ₀) =
        tjBalancedGroundEnergy G params e • flavorPermOp π Ψ₀ := by
      rw [← flavorPermOp_tjOp_singleHole G params π hΨ₀_mem, hHΨ₀, map_smul]
    rw [hperm_Ψ₀] at hH_perm; obtain ⟨c, hc⟩ := hcoeff _ hH_perm
    have hsum : (Equiv.Perm.sign π : ℝ) * ∑ τ, A τ = c * ∑ τ, A τ := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Fintype.sum_equiv (Equiv.mulLeft (extendPerm0 π)⁻¹) _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_; have h := congrFun hc τ
      simp only [Pi.smul_apply, smul_eq_mul, Equiv.coe_mulLeft] at h ⊢; exact h
    have hsum_pos : 0 < ∑ τ, A τ := Finset.sum_pos (fun τ _ ↦ hA_pos τ) Finset.univ_nonempty
    have hrel := congrFun hc (extendPerm0 π * σ)
    rw [mul_right_cancel₀ hsum_pos.ne' hsum.symm, inv_mul_cancel_left] at hrel
    exact (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hperm_sq π)) hrel).symm
  obtain ⟨A_sing, hA_sing_pos, hΨ₀_sing⟩ := exists_pos_eq_sum_flavorSingletState e hA_pos hinv
  have hsum_in (w f : Equiv.Perm (Fin (N + 1)) → ℝ) :
      fockInner (∑ σ, w σ • signedPermState e id σ) (∑ σ, f σ • signedPermState e id σ) =
        dotProduct w f := by
    rw [fockInner_sum_left]; simp_rw [fockInner_smul_left, fockInner_sum_right,
      fockInner_smul_right]; simp only [dotProduct]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [signedPermState_inner e σ]; rw [Finset.sum_eq_single σ] <;> simp_all [Ne.symm]
  refine ⟨A_sing, hA_sing_pos, hΨ₀_sing ▸ hHΨ₀, ?_, ?_⟩
  · intro φ hφ
    rw [flavorBalancedSubspace_eq_span_signedPermState e,
      Submodule.mem_span_range_iff_exists_fun] at hφ
    obtain ⟨w, rfl⟩ := hφ
    rw [hsum_in w w, tjOp_sum_signedPermState, hsum_in w _]
    exact hrayleigh w
  · intro φ hφ hHφ
    rw [flavorBalancedSubspace_eq_span_signedPermState e,
      Submodule.mem_span_range_iff_exists_fun] at hφ
    obtain ⟨w, rfl⟩ := hφ; obtain ⟨c, rfl⟩ := hcoeff w hHφ; refine ⟨c, ?_⟩
    rw [← hΨ₀_sing, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

private lemma tjSector_le_singleHole (n : Fin N → ℕ) :
    TJFlavorSectorSubspace (V := V) n ≤ SingleHoleSubspace (V := V) (N := N) :=
  Submodule.span_le.mpr <| by rintro _ ⟨_, hS, rfl⟩; exact fockBasis_mem_singleHoleSubspace hS.1

private lemma tjOp_mem_flavorSectorSubspace (G : SimpleGraph V) (params : TJParams G)
    (n : Fin N → ℕ) {φ : FockSpace V N} (hφ : φ ∈ TJFlavorSectorSubspace n) :
    tjOp G params φ ∈ TJFlavorSectorSubspace n := by
  classical
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hφ
  rintro _ ⟨S, ⟨hS, rfl⟩, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  rw [tjOp_def, LinearMap.add_apply, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [hubbardOp_def, LinearMap.add_apply]; refine Submodule.add_mem _ ?_ ?_
    · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ ?_)
      rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun w _ ↦ ?_
      split_ifs with hadj
      · rw [projHoppingOp_fockBasis_singleHole params.t (G.ne_of_adj hadj) c]
        split_ifs with h1 h2 <;> try exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
            ⟨SingleHoleState.isSingleHoleConfig_toModeSet _, tjFlavorCounts_hop c _ h1⟩, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
            ⟨SingleHoleState.isSingleHoleConfig_toModeSet _, tjFlavorCounts_hop c _ h2⟩, rfl⟩)
      · exact Submodule.zero_mem _
    · dsimp only [LinearMap.comp_apply]
      rw [gutzwillerProj_fockBasis, ite_eq_left hS.1, densityInteractionOp_fockBasis, map_smul,
        gutzwillerProj_fockBasis, ite_eq_left hS.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hS, rfl⟩, rfl⟩)
  · rw [totalHeisenbergOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ ?_)
    rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun w _ ↦ ?_
    split_ifs with hadj
    · rw [heisenbergBondOp_fockBasis_singleHole (params.J u w) (G.ne_of_adj hadj) c]
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨_, ⟨SingleHoleState.isSingleHoleConfig_toModeSet _,
            tjFlavorCounts_swapSites c u w⟩, rfl⟩)
          (Submodule.subset_span ⟨_, ⟨hS, rfl⟩, rfl⟩))
    · exact Submodule.zero_mem _
  · rw [totalSingletHoppingOp_def, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hw
    · have hsp := singletHoppingOp_fockBasis_singleHole_span (params.K i j k)
        (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) hw.2.2 c
      by_cases hck : c.hole = k
      · obtain ⟨r₁, r₂, hEq⟩ := hsp.2 hck
        rw [hEq]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
          ⟨SingleHoleState.isSingleHoleConfig_toModeSet _, tjFlavorCounts_hop c _ hck⟩, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
            ⟨SingleHoleState.isSingleHoleConfig_toModeSet _,
              (tjFlavorCounts_swapSites _ j k).trans (tjFlavorCounts_hop c _ hck)⟩, rfl⟩))
      · rw [hsp.1 hck]; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

private lemma tjExists_flavorSector_decomp {ψ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    ∃ ψ_sec : (Fin N → ℕ) → FockSpace V N, (∀ n, ψ_sec n ∈ TJFlavorSectorSubspace n) ∧
      ψ = ∑ n ∈ (Finset.univ.image (tjFlavorCounts (V := V) (N := N))), ψ_sec n := by
  classical
  have hnot_hole {S : Finset (V ×ₗ Fin N)} (hS : ¬ IsSingleHoleConfig S) : fockBasis.repr ψ S = 0 :=
    tjSpan_mem_eq_zero (Finsupp.lapply S ∘ₗ fockBasis.repr.toLinearMap) hψ fun T hT ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
      rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]; rintro rfl; exact hS hT
  let ψ_sec (n : Fin N → ℕ) : FockSpace V N := ∑ S ∈ Finset.univ.filter
    (fun S : Finset (V ×ₗ Fin N) ↦ IsSingleHoleConfig S ∧ tjFlavorCounts S = n),
    fockBasis.repr ψ S • fockBasis S
  refine ⟨ψ_sec, fun n ↦ Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨S, (Finset.mem_filter.mp hS).2, rfl⟩), ?_⟩
  rw [← fockBasis.sum_repr ψ, show (∑ S : Finset (V ×ₗ Fin N), fockBasis.repr ψ S • fockBasis S) =
      ∑ S ∈ Finset.univ.filter IsSingleHoleConfig, fockBasis.repr ψ S • fockBasis S by
    rw [← Finset.sum_subset (Finset.filter_subset IsSingleHoleConfig Finset.univ)]
    exact fun S _ hnot ↦ by
      rw [hnot_hole (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_smul],
    ← Finset.sum_fiberwise_of_maps_to (g := tjFlavorCounts) (t := Finset.univ.image tjFlavorCounts)
      (fun S _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ S))]
  exact Finset.sum_congr rfl fun n _ ↦ by
    dsimp only [ψ_sec]; congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma neg_one_pow_sq_tj (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma tjFlavorCounts_insert_erase {a b : Fin N} (hab : a ≠ b)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleHoleConfig S) (hna : tjFlavorCounts S a = 0)
    {k : V} (hkb : modeIdx k b ∈ S) :
    IsSingleHoleConfig (insert (modeIdx k a) (S.erase (modeIdx k b))) ∧
    tjFlavorCounts (insert (modeIdx k a) (S.erase (modeIdx k b))) =
      Function.update (Function.update (tjFlavorCounts S) a 1) b (tjFlavorCounts S b - 1) := by
  classical
  have ha_not : modeIdx k a ∉ S.erase (modeIdx k b) := fun h ↦ by
    have : 0 < tjFlavorCounts S a := by
      simp only [tjFlavorCounts]; exact Finset.card_pos.mpr
        ⟨modeIdx k a, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h, rfl⟩⟩
    omega
  refine ⟨⟨fun v ↦ ?_, ?_⟩, ?_⟩
  · have hc := tjCard_filter_insert_erase hkb ha_not (fun p ↦ (ofLex p).1 = v)
    have hcard : ((insert (modeIdx k a) (S.erase (modeIdx k b))).filter
        (fun p ↦ (ofLex p).1 = v)).card = (S.filter (fun p ↦ (ofLex p).1 = v)).card :=
      if h : v = k then hc.1 h.symm h.symm else hc.2 (Ne.symm h) (Ne.symm h)
    rw [hcard]; exact hS.1 v
  · rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_add_one hkb]; exact hS.2
  · have ha_mem_not : modeIdx k a ∉ S := fun hm ↦
      ha_not (Finset.mem_erase.mpr ⟨fun heq ↦ hab (congr_arg (fun q ↦ (ofLex q).2) heq), hm⟩)
    ext c; simp only [tjFlavorCounts, Finset.filter_insert, Finset.filter_erase,
      Function.update_apply]
    have hsnda : (ofLex (modeIdx k a)).2 = a := rfl
    have hsndb : (ofLex (modeIdx k b)).2 = b := rfl
    rw [hsnda]
    by_cases hac : a = c
    · subst hac; have hna' : {p ∈ S | (ofLex p).2 = a}.card = 0 := by
        simpa [tjFlavorCounts] using hna
      have hkb_not : modeIdx k b ∉ {p ∈ S | (ofLex p).2 = a} :=
        fun h ↦ hab.symm (Finset.mem_filter.mp h).2
      have hka_not : modeIdx k a ∉ {p ∈ S | (ofLex p).2 = a} :=
        fun h ↦ ha_mem_not (Finset.mem_filter.mp h).1
      simp only [↓reduceIte, hab]
      rw [Finset.erase_eq_of_notMem hkb_not, Finset.card_insert_of_notMem hka_not, hna']
    · by_cases hbc : b = c
      · subst hbc; simp only [hac, ↓reduceIte]
        rw [Finset.card_erase_of_mem (s := S.filter (fun p ↦ (ofLex p).2 = b))
          (Finset.mem_filter.mpr ⟨hkb, rfl⟩)]
      · have hkb_not : modeIdx k b ∉ {p ∈ S | (ofLex p).2 = c} :=
          fun h ↦ hbc (Finset.mem_filter.mp h).2
        simp only [hac, Ne.symm hbc, Ne.symm hac, ↓reduceIte, Finset.erase_eq_of_notMem hkb_not]

private lemma tjFlavorRaiseLower_sector_step {a b : Fin N} {n : Fin N → ℕ}
    (hna : n a = 0) (_hnb : 2 ≤ n b) {φ : FockSpace V N} (hφ : φ ∈ TJFlavorSectorSubspace n) :
    flavorRaiseLower a b φ ∈
        TJFlavorSectorSubspace (Function.update (Function.update n a 1) b (n b - 1)) ∧
      flavorRaiseLower b a (flavorRaiseLower a b φ) = (n b : ℝ) • φ := by
  classical
  have hab : a ≠ b := fun h ↦ by subst h; omega
  refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ hx hy ↦ ⟨by rw [map_add]; exact Submodule.add_mem _ hx.1 hy.1,
      by rw [map_add, map_add, hx.2, hy.2, smul_add]⟩)
    (fun r _ _ hx ↦ ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hx.1,
      by rw [map_smul, map_smul, hx.2, smul_comm]⟩) hφ
  rintro _ ⟨S, ⟨hS_hole, rfl⟩, rfl⟩
  have ha_not_S (k : V) (hk : modeIdx k a ∈ S) : False := by
    have : 0 < tjFlavorCounts S a := by
      simp only [tjFlavorCounts]; exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    omega
  have hterm (k : V) : createOp k a (annihilateOp k b (fockBasis S)) =
      if modeIdx k b ∈ S then ((-1 : ℝ) ^ (S.filter (· < modeIdx k b)).card *
        (-1 : ℝ) ^ ((S.erase (modeIdx k b)).filter (· < modeIdx k a)).card) •
        fockBasis (insert (modeIdx k a) (S.erase (modeIdx k b))) else 0 := by
    rw [annihilateOp_fockBasis]; by_cases hkb : modeIdx k b ∈ S; swap; · simp [hkb]
    have hka_not : modeIdx k a ∉ S.erase (modeIdx k b) :=
      fun h ↦ ha_not_S k (Finset.mem_of_mem_erase h)
    simp only [hkb, ↓reduceIte, map_smul, createOp_fockBasis, hka_not, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [flavorRaiseLower_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_; rw [hterm]
    by_cases hkb : modeIdx k b ∈ S; swap; · rw [ite_eq_right hkb]; exact Submodule.zero_mem _
    rw [ite_eq_left hkb]; exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, tjFlavorCounts_insert_erase hab hS_hole hna hkb, rfl⟩)
  · rw [flavorRaiseLower_apply]
    conv_lhs => arg 2; ext k; rw [flavorRaiseLower_apply, map_sum, map_sum]
    have hstep_k (k : V) : (∑ j : V, createOp j b (annihilateOp j a
        (createOp k a (annihilateOp k b (fockBasis S))))) =
        if modeIdx k b ∈ S then fockBasis S else 0 := by
      rw [hterm k]; by_cases hkb : modeIdx k b ∈ S; swap
      · simp only [ite_eq_right hkb]; exact Finset.sum_eq_zero fun j _ ↦ by
          change createOp j b (annihilateOp j a 0) = 0; rw [map_zero, map_zero]
      have hka_not : modeIdx k a ∉ S.erase (modeIdx k b) :=
        fun h ↦ ha_not_S k (Finset.mem_of_mem_erase h)
      rw [ite_eq_left hkb, ite_eq_left hkb, Finset.sum_eq_single k]
      · simp only [map_smul, annihilateOp_fockBasis, Finset.mem_insert_self, ↓reduceIte,
          Finset.erase_insert hka_not, createOp_fockBasis, Finset.notMem_erase,
          Finset.insert_erase hkb, smul_smul]
        rw [show ((insert (modeIdx k a) (S.erase (modeIdx k b))).filter (· < modeIdx k a)).card =
            ((S.erase (modeIdx k b)).filter (· < modeIdx k a)).card by
            rw [Finset.filter_insert, ite_eq_right (lt_irrefl _)],
          show ((S.erase (modeIdx k b)).filter (· < modeIdx k b)).card =
            (S.filter (· < modeIdx k b)).card by
            rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)],
          show ∀ u v : ℝ, u * v * v * u = (u * u) * (v * v) from fun u v ↦ by ring,
          neg_one_pow_sq_tj, neg_one_pow_sq_tj, one_mul, one_smul]
      · intro j _ hjk
        have hja_not : modeIdx j a ∉ insert (modeIdx k a) (S.erase (modeIdx k b)) := by
          simp only [Finset.mem_insert, Finset.mem_erase]; rintro (heq | ⟨_, hpS⟩)
          · exact hjk (congr_arg (fun p ↦ (ofLex p).1) heq)
          · exact ha_not_S j hpS
        rw [map_smul, annihilateOp_fockBasis, ite_eq_right hja_not, smul_zero, map_zero]
      · exact fun h ↦ absurd (Finset.mem_univ k) h
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ hstep_k k, ← Finset.sum_filter,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]; congr 1; rw [Nat.cast_inj]
    simp only [tjFlavorCounts]; refine Finset.card_bij (fun k _ ↦ modeIdx k b)
      (fun _ hk ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩)
      (fun _ _ _ _ heq ↦ congr_arg (fun p ↦ (ofLex p).1) heq) fun p hp ↦ ?_
    obtain ⟨hpS, hpb⟩ := Finset.mem_filter.mp hp
    have hp_eq : modeIdx (ofLex p).1 b = p := ofLex_inj.mp (Prod.ext rfl hpb.symm)
    exact ⟨(ofLex p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm ▸ hpS⟩, hp_eq⟩

private lemma flavorRaiseLower_flavorSingletState_zero (e : Fin (N + 1) ≃o V) (i : Fin (N + 1))
    {a b : Fin N} (hab : a ≠ b) : flavorRaiseLower b a (flavorSingletState e i) = 0 := by
  classical
  let s := extendPerm0 (Equiv.swap a b)
  let swapSet (τ : Equiv.Perm (Fin (N + 1))) : Finset (V ×ₗ Fin N) :=
    insert (modeIdx (e (τ.symm (Fin.succ a))) b)
      ((permSingleHoleState e id τ).toModeSet.erase (modeIdx (e (τ.symm (Fin.succ a))) a))
  have hka_fst (x : V) (c : Fin N) : (ofLex (modeIdx x c)).1 = x := rfl
  have hka_snd (x : V) (c : Fin N) : (ofLex (modeIdx x c)).2 = c := rfl
  have hmem_iff (ρ : Equiv.Perm (Fin (N + 1))) (p : V ×ₗ Fin N) :
      p ∈ (permSingleHoleState e id ρ).toModeSet ↔
        ρ (e.symm (ofLex p).1) = Fin.succ (ofLex p).2 := by
    rw [SingleHoleState.mem_toModeSet, permSingleHoleState_occ]
    rcases Fin.eq_zero_or_eq_succ (ρ (e.symm (ofLex p).1)) with h | ⟨m, h⟩ <;>
      simp [h, (Fin.succ_ne_zero _).symm]
  have hsingle (ρ : Equiv.Perm (Fin (N + 1))) :
      flavorRaiseLower b a (fockBasis (permSingleHoleState e id ρ).toModeSet) =
        fockBasis (swapSet ρ) := by
    set S := (permSingleHoleState e id ρ).toModeSet; set k := ρ.symm (Fin.succ a)
    have hka : modeIdx (e k) a ∈ S := (hmem_iff ρ _).mpr (by
      rw [hka_fst, hka_snd, e.symm_apply_apply]; simp [k])
    have hkb_not : modeIdx (e k) b ∉ S.erase (modeIdx (e k) a) := fun hmem ↦ by
      have hm := (hmem_iff ρ _).mp (Finset.mem_of_mem_erase hmem)
      rw [hka_fst, hka_snd, e.symm_apply_apply] at hm
      simp only [k, Equiv.apply_symm_apply, Fin.succ_inj] at hm; exact hab hm
    rw [flavorRaiseLower_apply, ← Fintype.sum_equiv e
      (fun r ↦ createOp (e r) b (annihilateOp (e r) a (fockBasis S)))
      (fun v ↦ createOp v b (annihilateOp v a (fockBasis S))) (fun _ ↦ rfl), Finset.sum_eq_single k]
    · rw [annihilateOp_fockBasis, ite_eq_left hka, map_smul, createOp_fockBasis,
        ite_eq_right hkb_not, smul_smul]
      have hlt_iff {c : Fin N} {p : V ×ₗ Fin N} (hp : p ∈ S) (hne : p ≠ modeIdx (e k) a) :
          p < modeIdx (e k) c ↔ (ofLex p).1 < e k := by
        have h1 : (ofLex p).1 ≠ e k := fun h1 ↦ hne <| Finset.card_le_one.mp
          ((permSingleHoleState e id ρ).isSingleHoleConfig_toModeSet.1 (e k)) p
          (Finset.mem_filter.mpr ⟨hp, h1⟩) (modeIdx (e k) a) (Finset.mem_filter.mpr ⟨hka, rfl⟩)
        rw [← toLex_ofLex p]; exact ⟨fun h ↦ (Prod.Lex.toLex_lt_toLex.mp h).elim id
          (fun h2 ↦ absurd h2.1 h1), fun h ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)⟩
      rw [show (S.erase (modeIdx (e k) a)).filter (· < modeIdx (e k) b) =
          S.filter (· < modeIdx (e k) a) by
        ext p; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, hp⟩, hlt⟩ ↦ ⟨hp, (hlt_iff hp hne).mpr ((hlt_iff hp hne).mp hlt)⟩,
          fun ⟨hp, hlt⟩ ↦ let hne : p ≠ modeIdx (e k) a := fun h ↦ lt_irrefl _ (h ▸ hlt)
            ⟨⟨hne, hp⟩, (hlt_iff hp hne).mpr ((hlt_iff hp hne).mp hlt)⟩⟩,
        neg_one_pow_sq_tj, one_smul]
    · intro r _ hrk
      have hnot_r : modeIdx (e r) a ∉ S := fun hr ↦ by
        have hocc := (hmem_iff ρ _).mp hr
        rw [hka_fst, hka_snd, e.symm_apply_apply] at hocc
        exact hrk ((Equiv.symm_apply_eq ρ).mpr hocc.symm).symm
      rw [annihilateOp_fockBasis, ite_eq_right hnot_r, map_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have hsub (σ : Equiv.Perm (Fin (N + 1))) : swapSet σ ⊆ swapSet (s * σ) := by
    intro p hp; set σ' := s * σ
    have hsymm_a : σ'.symm (Fin.succ a) = σ.symm (Fin.succ b) := by
      rw [Equiv.symm_apply_eq]; simp [σ', s]
    simp only [swapSet, hsymm_a, Finset.mem_insert, Finset.mem_erase, hmem_iff, σ', s,
      Equiv.Perm.mul_apply] at hp ⊢
    rcases hp with rfl | ⟨hne, hp⟩
    · exact Or.inr ⟨fun heq ↦ hab (congr_arg (fun q ↦ (ofLex q).2) heq).symm, by
        rw [hka_fst, hka_snd, e.symm_apply_apply, Equiv.apply_symm_apply, extendPerm0_succ,
          Equiv.swap_apply_left]⟩
    · have hfst_p : (ofLex p).1 = e (σ.symm (Fin.succ (ofLex p).2)) := by
        simpa using (congr_arg e ((Equiv.symm_apply_eq σ).mpr hp.symm)).symm
      have hma : (ofLex p).2 ≠ a := fun heq ↦
        hne (ofLex_inj.mp (Prod.ext (by rw [hfst_p, heq]; rfl) heq))
      by_cases hmb : (ofLex p).2 = b
      · left; exact ofLex_inj.mp (Prod.ext (by rw [hfst_p, hmb]; rfl) hmb)
      · exact Or.inr ⟨fun heq ↦ hmb (by
          have h1 : e.symm (ofLex p).1 = σ.symm (Fin.succ b) := by
            have := congr_arg (fun q ↦ e.symm (ofLex q).1) heq
            rwa [hka_fst, e.symm_apply_apply] at this
          rw [h1, Equiv.apply_symm_apply, Fin.succ_inj] at hp; exact hp.symm),
          by rw [hp, extendPerm0_succ, Equiv.swap_apply_of_ne_of_ne hma hmb]⟩
  have hpair (σ : Equiv.Perm (Fin (N + 1))) : flavorRaiseLower b a (signedPermState e id σ) +
      flavorRaiseLower b a (signedPermState e id (s * σ)) = 0 := by
    have hfock_eq : flavorRaiseLower b a (fockBasis (permSingleHoleState e id σ).toModeSet) =
        flavorRaiseLower b a (fockBasis (permSingleHoleState e id (s * σ)).toModeSet) := by
      rw [hsingle, hsingle]; congr 1; refine Finset.Subset.antisymm (hsub σ) ?_
      have hback := hsub (s * σ)
      rwa [← mul_assoc, show s * s = 1 from by simp [s, ← extendPerm0_mul], one_mul] at hback
    rw [signedPermState_def, signedPermState_def, map_smul, map_smul, ← hfock_eq, ← add_smul]
    have hsymm : (s * σ).symm 0 = σ.symm 0 := (Equiv.symm_apply_eq _).mpr (by simp [s])
    rw [permSignFactor_def, permSignFactor_def, hsymm, map_mul, show Equiv.Perm.sign s = -1 from
      by simp [s, Equiv.Perm.sign_swap hab], Units.val_mul, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_neg, Int.cast_one, show (-1 : ℝ) ^ ((σ.symm 0 : Fin (N + 1)) : ℕ) *
        (Equiv.Perm.sign σ : ℝ) + (-1 : ℝ) ^ ((σ.symm 0 : Fin (N + 1)) : ℕ) *
        (-1 * (Equiv.Perm.sign σ : ℝ)) = 0 by ring, zero_smul]
  rw [flavorSingletState_def, map_smul, map_sum]
  have hdouble : (2 : ℝ) • (∑ σ : Equiv.Perm (Fin (N + 1)),
      flavorRaiseLower b a (if σ i = 0 then signedPermState e id σ else 0)) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [(Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun _ ↦ rfl).symm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have h0_iff : (s * σ) i = 0 ↔ σ i = 0 := by
      rw [Equiv.Perm.mul_apply]; rcases Fin.eq_zero_or_eq_succ (σ i) with h | ⟨m, h⟩ <;> simp [h, s]
    change flavorRaiseLower b a (if σ i = 0 then signedPermState e id σ else 0) +
      flavorRaiseLower b a (if (s * σ) i = 0 then signedPermState e id (s * σ) else 0) = 0
    by_cases hσ : σ i = 0
    · simp only [ite_eq_left hσ, ite_eq_left (h0_iff.mpr hσ), hpair σ]
    · simp only [ite_eq_right hσ, ite_eq_right (fun h ↦ hσ (h0_iff.mp h)), map_zero, add_zero]
  rw [(smul_eq_zero.mp hdouble).resolve_left (by norm_num), smul_zero]

private lemma tjFlavorCounts_eq_one_of_no_zero (hcardV : Fintype.card V = N + 1)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleHoleConfig S)
    (hk0 : (Finset.univ.filter (fun c : Fin N ↦ tjFlavorCounts S c = 0)).card = 0) :
    tjFlavorCounts S = fun _ : Fin N ↦ 1 := by
  have h1 := hS.2; have h2 := tjSum_flavorCounts S
  have hne0 (c : Fin N) : 1 ≤ tjFlavorCounts S c := Nat.pos_of_ne_zero fun h ↦ by
    have hpos : 0 < (Finset.univ.filter (fun c : Fin N ↦ tjFlavorCounts S c = 0)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩⟩
    omega
  have hsum : ∑ _a : Fin N, (1 : ℕ) = ∑ a : Fin N, tjFlavorCounts S a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
  exact funext fun c ↦ ((Finset.sum_eq_sum_iff_of_le fun a _ ↦ hne0 a).mp hsum c
    (Finset.mem_univ c)).symm

private lemma tjFlavorSector_ground_state_step (hcardV : Fintype.card V = N + 1)
    (G : SimpleGraph V) (params : TJParams G) (e : Fin (N + 1) ≃o V)
    {A_sing : Fin (N + 1) → ℝ}
    (hfb_ray : ∀ φ ∈ FlavorBalancedSubspace (V := V) (N := N),
      tjBalancedGroundEnergy G params e * fockInner φ φ ≤ fockInner φ (tjOp G params φ))
    (huniq_fb : ∀ ψ ∈ FlavorBalancedSubspace (V := V) (N := N),
      tjOp G params ψ = tjBalancedGroundEnergy G params e • ψ →
      ∃ c : ℝ, ψ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i)
    (k : ℕ) (n : Fin N → ℕ)
    (hex : ∃ S : Finset (V ×ₗ Fin N), IsSingleHoleConfig S ∧ tjFlavorCounts S = n)
    (hk : (Finset.univ.filter (fun c : Fin N ↦ n c = 0)).card = k)
    {φ : FockSpace V N} (hφ : φ ∈ TJFlavorSectorSubspace n) :
    tjBalancedGroundEnergy G params e * fockInner φ φ ≤ fockInner φ (tjOp G params φ) ∧
      (tjOp G params φ = tjBalancedGroundEnergy G params e • φ →
        ∃ c : ℝ, φ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) := by
  classical
  have hinner_rl (a b : Fin N) (x y : FockSpace V N) :
      fockInner (flavorRaiseLower a b x) y = fockInner x (flavorRaiseLower b a y) := by
    rw [flavorRaiseLower_apply, flavorRaiseLower_apply, fockInner_sum_left, fockInner_sum_right]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [fockInner_createOp, ← fockInner_symm, ← fockInner_createOp, fockInner_symm]
  induction k generalizing n φ with
  | zero =>
    obtain ⟨S, hS, hnS⟩ := hex; subst hnS; rw [tjFlavorCounts_eq_one_of_no_zero hcardV hS hk] at hφ
    have hφ_fb : φ ∈ FlavorBalancedSubspace (V := V) (N := N) := by
      rw [flavorBalancedSubspace_def]
      refine (Submodule.span_le.mpr ?_) hφ
      rintro _ ⟨T, ⟨hT1, hT2⟩, rfl⟩
      exact Submodule.subset_span ⟨T, ⟨hT1, isFlavorBalanced_of_tjFlavorCounts hT2⟩, rfl⟩
    exact ⟨hfb_ray φ hφ_fb, fun hHφ ↦ huniq_fb φ hφ_fb hHφ⟩
  | succ m ih =>
    obtain ⟨S, hS, hnS⟩ := hex; subst hnS
    have hne1 : tjFlavorCounts S ≠ fun _ : Fin N ↦ 1 := fun h1 ↦ by
      have hemp : Finset.univ.filter (fun c : Fin N ↦ tjFlavorCounts S c = 0) = ∅ := by
        ext c; simp [h1]
      rw [hemp, Finset.card_empty] at hk; omega
    obtain ⟨a, ha⟩ : ∃ a : Fin N, tjFlavorCounts S a = 0 := by
      by_contra hall; push Not at hall; exact hne1 <| tjFlavorCounts_eq_one_of_no_zero hcardV hS
        (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ hall c))
    obtain ⟨b, hb⟩ : ∃ b : Fin N, 2 ≤ tjFlavorCounts S b := by
      have h1 := hS.2; have h2 := tjSum_flavorCounts S; by_contra hall; push Not at hall
      have hsp := Finset.add_sum_erase Finset.univ (fun c ↦ tjFlavorCounts S c) (Finset.mem_univ a)
      have hle : ∑ c ∈ Finset.univ.erase a, tjFlavorCounts S c ≤ (Finset.univ.erase a).card :=
        le_trans (Finset.sum_le_sum fun c _ ↦ show tjFlavorCounts S c ≤ 1 by
          have := hall c; omega) (by simp)
      have hcard_er : (Finset.univ.erase a).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have hN1 : 1 ≤ N := Fin.pos a; omega
    have hab : a ≠ b := fun h ↦ by subst h; omega
    let n' := Function.update (Function.update (tjFlavorCounts S) a 1) b (tjFlavorCounts S b - 1)
    let φ' := flavorRaiseLower a b φ
    obtain ⟨hφ'_mem, hraise⟩ := tjFlavorRaiseLower_sector_step ha hb hφ
    have hkm' : (Finset.univ.filter (fun c : Fin N ↦ n' c = 0)).card = m := by
      rw [show Finset.univ.filter (fun c : Fin N ↦ n' c = 0) =
          (Finset.univ.filter (fun c : Fin N ↦ tjFlavorCounts S c = 0)).erase a by
        ext c; simp only [n', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Function.update_apply]
        by_cases hcb : c = b; · subst hcb; simp [hab.symm]; omega
        · by_cases hca : c = a; · subst hca; simp [hab]
          · simp [hcb, hca],
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩), hk]; omega
    have hex_S' : ∃ S' : Finset (V ×ₗ Fin N), IsSingleHoleConfig S' ∧ tjFlavorCounts S' = n' := by
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by dsimp only [tjFlavorCounts] at hb; omega :
        0 < (S.filter (fun p ↦ (ofLex p).2 = b)).card)
      have hkb : modeIdx (ofLex p₀).1 b ∈ S := by
        rw [show modeIdx (ofLex p₀).1 b = p₀ from
          ofLex_inj.mp (Prod.ext rfl (Finset.mem_filter.mp hp₀).2.symm)]
        exact (Finset.mem_filter.mp hp₀).1
      exact ⟨_, tjFlavorCounts_insert_erase hab hS ha hkb⟩
    obtain ⟨ih_ray, ih_eig⟩ := ih n' hex_S' hkm' hφ'_mem
    have hnorm' : fockInner φ' φ' = (tjFlavorCounts S b : ℝ) * fockInner φ φ := by
      rw [hinner_rl, hraise, fockInner_smul_right]
    have hcomm_apply : tjOp G params φ' = flavorRaiseLower a b (tjOp G params φ) :=
      (flavorRaiseLower_comm_tjOp_singleHole G params hab (tjSector_le_singleHole _ hφ)).symm
    have hquad' : fockInner φ' (tjOp G params φ') =
        (tjFlavorCounts S b : ℝ) * fockInner φ (tjOp G params φ) := by
      obtain ⟨_, hraise_H⟩ :=
        tjFlavorRaiseLower_sector_step ha hb (tjOp_mem_flavorSectorSubspace G params _ hφ)
      rw [hcomm_apply, hinner_rl, hraise_H, fockInner_smul_right]
    have hnb_pos : (0 : ℝ) < (tjFlavorCounts S b : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by rw [hnorm', hquad'] at ih_ray; nlinarith, fun hHφ ↦ ?_⟩
    obtain ⟨c, hc⟩ := ih_eig (by rw [hcomm_apply, hHφ, map_smul])
    have hφ_zero : (tjFlavorCounts S b : ℝ) • φ = 0 := by
      rw [← hraise, hc, map_smul, show flavorRaiseLower b a
        (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) = 0 by
        simp only [map_sum, map_smul]; exact Finset.sum_eq_zero fun x _ ↦ by
          rw [flavorRaiseLower_flavorSingletState_zero e x hab, smul_zero], smul_zero]
    exact ⟨0, by simp [(smul_eq_zero.mp hφ_zero).resolve_left hnb_pos.ne']⟩

/-- For an `(N + 1)`-site simple graph `G` satisfying `SatisfiesConnectivityCondition G e` and
arbitrary nonnegative `t`-`J` couplings `params : TJParams G`, the single-hole ground state of
`tjOp G params` across the entire `SingleHoleSubspace` has energy
`tjBalancedGroundEnergy G params e` and is unique up to scaling, given by a strictly positive
linear combination of the `SU(N)` flavor-singlet states `flavorSingletState e i`. -/
theorem tjModel_subgraph_ground_state (hcardV : Fintype.card V = N + 1)
    (G : SimpleGraph V) (params : TJParams G) (e : Fin (N + 1) ≃o V)
    (hconn : SatisfiesConnectivityCondition G e) :
    ∃ A_sing : Fin (N + 1) → ℝ, (∀ i, 0 < A_sing i) ∧
      (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) ∈
        SingleHoleSubspace (V := V) (N := N) ∧
      tjOp G params (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) =
        tjBalancedGroundEnergy G params e •
          (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) ∧
      (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
        tjBalancedGroundEnergy G params e * fockInner ψ ψ ≤
          fockInner ψ (tjOp G params ψ)) ∧
      (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
        tjOp G params ψ = tjBalancedGroundEnergy G params e • ψ →
        ∃ c : ℝ, ψ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) := by
  classical
  obtain ⟨A_sing, hA_sing_pos, hH_sing, hfb_ray, huniq_fb⟩ :=
    existsUnique_tjBalanced_ground_state G params e hconn
  let E₀ := tjBalancedGroundEnergy G params e
  let Ψ_sing := ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i
  have hΨ_sing_mem : Ψ_sing ∈ SingleHoleSubspace (V := V) (N := N) := Submodule.sum_mem _
    fun i _ ↦ Submodule.smul_mem _ _ (flavorSingletState_mem_singleHoleSubspace e i)
  have hex_S_of_ne_zero {n : Fin N → ℕ} {φ : FockSpace V N} (hφ : φ ∈ TJFlavorSectorSubspace n)
      (hφ0 : φ ≠ 0) : ∃ S : Finset (V ×ₗ Fin N), IsSingleHoleConfig S ∧ tjFlavorCounts S = n := by
    by_contra hnone; apply hφ0
    exact tjSpan_mem_eq_zero LinearMap.id hφ fun S hS ↦ absurd ⟨S, hS⟩ hnone
  let S_sec := Finset.univ.image (tjFlavorCounts (V := V) (N := N))
  have horth_sec {u v : (Fin N → ℕ) → FockSpace V N}
      (hu : ∀ n, u n ∈ TJFlavorSectorSubspace n) (hv : ∀ n, v n ∈ TJFlavorSectorSubspace n) :
      fockInner (∑ n ∈ S_sec, u n) (∑ n ∈ S_sec, v n) = ∑ n ∈ S_sec, fockInner (u n) (v n) := by
    rw [fockInner_sum_left]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [fockInner_sum_right, Finset.sum_eq_single n]
    · exact fun m _ hmn ↦ fockInner_eq_zero_of_tjFlavorSectorSubspace hmn.symm (hu n) (hv m)
    · exact fun hnot ↦ absurd hn hnot
  refine ⟨A_sing, hA_sing_pos, hΨ_sing_mem, hH_sing, ?_, ?_⟩
  · intro ψ hψ; obtain ⟨ψ_sec, hψ_sec_mem, hψ_eq⟩ := tjExists_flavorSector_decomp hψ
    rw [show fockInner ψ ψ = ∑ n ∈ S_sec, fockInner (ψ_sec n) (ψ_sec n) by
        conv_lhs => rw [hψ_eq]; exact horth_sec hψ_sec_mem hψ_sec_mem,
      show fockInner ψ (tjOp G params ψ) =
          ∑ n ∈ S_sec, fockInner (ψ_sec n) (tjOp G params (ψ_sec n)) by
        conv_lhs => rw [hψ_eq, map_sum]
        exact horth_sec hψ_sec_mem
          fun m ↦ tjOp_mem_flavorSectorSubspace G params m (hψ_sec_mem m),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    by_cases hφ0 : ψ_sec n = 0; · simp [hφ0]
    · exact (tjFlavorSector_ground_state_step hcardV G params e hfb_ray huniq_fb _ n
        (hex_S_of_ne_zero (hψ_sec_mem n) hφ0) rfl (hψ_sec_mem n)).1
  · intro ψ hψ hHψ; obtain ⟨ψ_sec, hψ_sec_mem, hψ_eq⟩ := tjExists_flavorSector_decomp hψ
    have hdiff_sum : (∑ n ∈ S_sec, (tjOp G params (ψ_sec n) - E₀ • ψ_sec n)) = 0 := by
      simp only [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum]; rw [← hψ_eq, hHψ, sub_self]
    have hsec_eig (n : Fin N → ℕ) (hn : n ∈ S_sec) :
        tjOp G params (ψ_sec n) = E₀ • ψ_sec n := by
      have hdiff_mem (m : Fin N → ℕ) :
          tjOp G params (ψ_sec m) - E₀ • ψ_sec m ∈ TJFlavorSectorSubspace m :=
        Submodule.sub_mem _ (tjOp_mem_flavorSectorSubspace G params m (hψ_sec_mem m))
          (Submodule.smul_mem _ _ (hψ_sec_mem m))
      have hinner0 := congr_arg
        (fun χ ↦ fockInner (tjOp G params (ψ_sec n) - E₀ • ψ_sec n) χ) hdiff_sum
      rw [fockInner_sum_right, Finset.sum_eq_single n] at hinner0
      · rw [fockInner_zero_right, fockInner_self_eq_zero] at hinner0; exact sub_eq_zero.mp hinner0
      · exact fun m _ hmn ↦ fockInner_eq_zero_of_tjFlavorSectorSubspace hmn.symm
          (hdiff_mem n) (hdiff_mem m)
      · exact fun hnot ↦ absurd hn hnot
    have hex_c (n : Fin N → ℕ) (hn : n ∈ S_sec) : ∃ c : ℝ, ψ_sec n = c • Ψ_sing := by
      by_cases hφ0 : ψ_sec n = 0; · exact ⟨0, by simp [hφ0]⟩
      · exact (tjFlavorSector_ground_state_step hcardV G params e hfb_ray huniq_fb _ n
          (hex_S_of_ne_zero (hψ_sec_mem n) hφ0) rfl (hψ_sec_mem n)).2 (hsec_eig n hn)
    choose c hc using hex_c; refine ⟨∑ n ∈ S_sec.attach, c n.1 n.2, ?_⟩
    rw [hψ_eq, ← Finset.sum_attach S_sec (fun n ↦ ψ_sec n), Finset.sum_smul]
    exact Finset.sum_congr rfl fun n _ ↦ hc n.1 n.2

end SubgraphTJGroundState

section InlineSignErratumWitness

/-- Counterexample on `K_3` (`Fin 3`, `N = 2` flavors) demonstrating the sign discrepancy in the
inline definition of the three-site singlet hopping operator with `+K_{ijk}` (`K > 0`): omitting
the minus sign yields a strictly positive off-diagonal matrix element `+1/2 > 0` between adjacent
signed permutation states, contradicting the `-K/2 < 0` negative off-diagonal matrix element
and forcing the uniform `|FS⟩` expectation above a sign-alternating single-hole state when the
flipped three-site term dominates nearest-neighbor hopping. -/
theorem inline_K_sign_omission_counterexample :
    let e := OrderIso.refl (Fin 3)
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
    let σ : Equiv.Perm (Fin 3) := τ * Equiv.swap 0 2
    let unflippedK : Module.End ℝ (FockSpace (Fin 3) 2) :=
      -(singletHoppingOp (V := Fin 3) (N := 2) 1 0 1 2 +
        singletHoppingOp (V := Fin 3) (N := 2) 1 2 1 0)
    fockInner (signedPermState e id σ) (unflippedK (signedPermState e id τ)) = 1 / 2 ∧
    let ψ_alt : FockSpace (Fin 3) 2 :=
      (1 / Real.sqrt 2 : ℝ) • (signedPermState e id τ - signedPermState e id σ)
    let ψ_sym : FockSpace (Fin 3) 2 :=
      (1 / Real.sqrt 2 : ℝ) • (signedPermState e id τ + signedPermState e id σ)
    fockInner ψ_alt (unflippedK ψ_alt) < fockInner ψ_sym (unflippedK ψ_sym) := by
  intro e τ σ unflippedK
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := h01.symm
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := h12.symm
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := h02.symm
  have hab : (0 : Fin 2) ≠ 1 := by decide
  have hba : (1 : Fin 2) ≠ 0 := hab.symm
  have hτ2 : τ 2 = 0 := by decide
  have hτ0 : τ 0 = (0 : Fin 2).succ := by decide
  have hτ1 : τ 1 = (1 : Fin 2).succ := by decide
  have hσ0 : σ 0 = 0 := by decide
  have hσ2 : σ 2 = (0 : Fin 2).succ := by decide
  have hσ1 : σ 1 = (1 : Fin 2).succ := by decide
  let σ' : Equiv.Perm (Fin 3) := τ * Equiv.swap 1 2 * Equiv.swap 0 1
  have hne_στ : σ ≠ τ := by decide
  have hne_στ' : σ ≠ σ' := by decide
  have hne_τσ' : τ ≠ σ' := by decide
  have hτ'_eq : σ * Equiv.swap 2 0 = τ := by decide
  have hact_τ0 : singletHoppingOp (V := Fin 3) (N := 2) 1 0 1 2 (signedPermState e id τ) =
      (-1 / 2 : ℝ) • signedPermState e id σ + (-1 / 2 : ℝ) • signedPermState e id σ' := by
    simpa [e, σ, σ'] using
      singletHoppingOp_signedPermState e id (1 : ℝ) h01 h12 h02 τ hτ2 hτ0 hτ1 hab
  have hact_τ2 : singletHoppingOp (V := Fin 3) (N := 2) 1 2 1 0 (signedPermState e id τ) = 0 := by
    have hne : (permSingleHoleState e id τ).hole ≠ (0 : Fin 3) := by
      rw [permSingleHoleState_hole]; simp [e, show τ.symm 0 = 2 from by decide]
    rw [signedPermState_def, map_smul,
      (singletHoppingOp_fockBasis_singleHole_span 1 h21 h10 h20 _).1 hne, smul_zero]
  have hact_τ : unflippedK (signedPermState e id τ) =
      (1 / 2 : ℝ) • signedPermState e id σ + (1 / 2 : ℝ) • signedPermState e id σ' := by
    simp only [unflippedK, LinearMap.neg_apply, LinearMap.add_apply, hact_τ0, hact_τ2,
      neg_add, ← neg_smul]
    norm_num
  have hact_σ2 : singletHoppingOp (V := Fin 3) (N := 2) 1 2 1 0 (signedPermState e id σ) =
      (-1 / 2 : ℝ) • signedPermState e id τ +
        (-1 / 2 : ℝ) • signedPermState e id (σ * Equiv.swap 1 0 * Equiv.swap 2 1) := by
    simpa [e, hτ'_eq] using
      singletHoppingOp_signedPermState e id (1 : ℝ) h21 h10 h20 σ hσ0 hσ2 hσ1 hab
  have hact_σ0 : singletHoppingOp (V := Fin 3) (N := 2) 1 0 1 2 (signedPermState e id σ) = 0 := by
    have hne : (permSingleHoleState e id σ).hole ≠ (2 : Fin 3) := by
      rw [permSingleHoleState_hole]; simp [e, show σ.symm 0 = 0 from by decide]
    rw [signedPermState_def, map_smul,
      (singletHoppingOp_fockBasis_singleHole_span 1 h01 h12 h02 _).1 hne, smul_zero]
  let σ'' : Equiv.Perm (Fin 3) := σ * Equiv.swap 1 0 * Equiv.swap 2 1
  have hne_σσ'' : σ ≠ σ'' := by decide
  have hne_τσ'' : τ ≠ σ'' := by decide
  have hact_σ : unflippedK (signedPermState e id σ) =
      (1 / 2 : ℝ) • signedPermState e id τ + (1 / 2 : ℝ) • signedPermState e id σ'' := by
    simp only [unflippedK, LinearMap.neg_apply, LinearMap.add_apply, hact_σ0, hact_σ2,
      neg_add, ← neg_smul]
    norm_num; rfl
  have hpos : fockInner (signedPermState e id σ) (unflippedK (signedPermState e id τ)) = 1 / 2 := by
    rw [hact_τ, fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
      signedPermState_inner e σ σ, signedPermState_inner e σ σ',
      ite_eq_left rfl, ite_eq_right hne_στ']
    ring
  refine ⟨hpos, ?_⟩
  intro ψ_alt ψ_sym
  have hsymm_act :
      fockInner (signedPermState e id τ) (unflippedK (signedPermState e id σ)) = 1 / 2 := by
    rw [hact_σ, fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
      signedPermState_inner e τ τ, signedPermState_inner e τ σ'',
      ite_eq_left rfl, ite_eq_right hne_τσ'']
    ring
  have hσ_inner :
      fockInner (signedPermState e id σ) (unflippedK (signedPermState e id σ)) = 0 := by
    rw [hact_σ, fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
      signedPermState_inner e σ τ, signedPermState_inner e σ σ'',
      ite_eq_right hne_στ, ite_eq_right hne_σσ'']
    ring
  have hτ_inner :
      fockInner (signedPermState e id τ) (unflippedK (signedPermState e id τ)) = 0 := by
    rw [hact_τ, fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
      signedPermState_inner e τ σ, signedPermState_inner e τ σ',
      ite_eq_right hne_στ.symm, ite_eq_right hne_τσ']
    ring
  have hsqrt : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hinner_alt : fockInner ψ_alt (unflippedK ψ_alt) = -(1 / 2 : ℝ) := by
    dsimp only [ψ_alt]
    rw [fockInner_smul_left, map_smul, fockInner_smul_right, sub_eq_add_neg,
      ← neg_one_smul ℝ (signedPermState e id σ), fockInner_add_left, fockInner_smul_left,
      map_add, map_smul, fockInner_add_right, fockInner_add_right, fockInner_smul_right,
      fockInner_smul_right, hτ_inner, hsymm_act, hpos, hσ_inner]
    linarith [hsqrt, show (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) *
      (0 + -(1 / 2) + (-1 * (1 / 2) + -1 * (-1 * 0)))) =
      -((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) by ring]
  have hinner_sym : fockInner ψ_sym (unflippedK ψ_sym) = 1 / 2 := by
    dsimp only [ψ_sym]
    rw [fockInner_smul_left, map_smul, fockInner_smul_right, fockInner_add_left, map_add,
      fockInner_add_right, fockInner_add_right, hτ_inner, hsymm_act, hpos, hσ_inner]
    linarith [hsqrt, show (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) *
      (0 + 1 / 2 + (1 / 2 + 0))) =
      (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) by ring]
  linarith

end InlineSignErratumWitness

end Papers.arxiv_2307_09500
