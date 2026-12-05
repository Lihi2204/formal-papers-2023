/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Herfort, Karl H. Hofmann,
   Francesco G. Russo, "A short note on coproducts of abelian pro-Lie groups", arXiv:2304.11544
   (v1), https://arxiv.org/abs/2304.11544v1, DOI: https://doi.org/10.1007/s00605-023-01915-1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11544.ConvergentFamily
public import Papers.arxiv_2304_11544.ConditionalCoproduct

/-!
# Closed Lie Kernel Finiteness and Tychonov's Conditional Coproduct Theorem (`arXiv:2304.11544v1`)

This module proves the main results of `cond-3.tex`
(`arXiv:2304.11544v1`, 2023-04-23), strictly inside `namespace Papers.arxiv_2304_11544`:

1. **Closed Lie kernel finiteness (`\label{l:JN-finite}`, `cond-3.tex:285-303`)**:
   because each finite-dimensional real Lie quotient $H/N$ has no small subgroups, every
   convergent family into $H$ maps all but finitely many factors $A_j$ into each closed Lie
   quotient kernel $N \in \mathcal{N}(H)$.
2. **Tychonov's conditional coproduct theorem (`\label{t:tychonov}`, `cond-3.tex:191-200`,
   `cond-3.tex:307-366`)**: assembling the finite-support quotient lifts
   $\omega_N(x) = \prod_{j \in J_N} \psi_j(x_j) N$ across the filter basis of closed Lie quotient
   kernels via the projective-limit universal property, and proving uniqueness via Hausdorffness and
   finite-truncation net convergence, we show that $P = \prod_{j \in J} A_j$ with canonical
   embeddings `AbProLieGrpCat.piEmbedding` is the conditional coproduct in `AbProLieGrpCat`,
   together with its uniqueness corollaries up to canonical isomorphism via Proposition
   `\label{p:condprodunique}` (`cond-3.tex:308-309`).
3. **Intended-domain witnesses and sharpness counterexamples**: concrete infinite-dimensional
   non-Lie (`ℕ → Circle`), profinite (`ℕ → CantorGroup`), and non-compact connected
   (`ℕ → Multiplicative ℝ`) witnesses, explicit projection lift verification, and sharpness
   counterexamples showing that convergence cannot be omitted.

## Main declarations

- `Papers.arxiv_2304_11544.IsConvergentFamily.finite_not_subset_of_isClosedLieKernel`,
  `Papers.arxiv_2304_11544.IsConvergentInAbProLie.finite_not_subset_of_isClosedLieKernel`
- `Papers.arxiv_2304_11544.continuousMonoidHom_pi_eq_of_comp_mulSingle_eq`,
  `Papers.arxiv_2304_11544.existsUnique_continuousMonoidHom_pi_of_isConvergentFamily`,
  `Papers.arxiv_2304_11544.piObj_isConditionalCoproductOf`,
  `Papers.arxiv_2304_11544.piObj_isConditionalCoproduct`,
  `Papers.arxiv_2304_11544.piObj_isConditionalCoproductOfSub`,
  `Papers.arxiv_2304_11544.piObj_isConditionalCoproductSub`,
  `Papers.arxiv_2304_11544.piObj_unique_iso_of_isConditionalCoproductOf`,
  `Papers.arxiv_2304_11544.piObj_nonempty_iso_of_isConditionalCoproduct`,
  `Papers.arxiv_2304_11544.piObj_continuousMulEquiv_of_isConditionalCoproductOf`
- `Papers.arxiv_2304_11544.not_exists_continuousMonoidHom_lift_const_id_circle`,
  `Papers.arxiv_2304_11544.finite_not_subset_bot_circle_finCutoff`,
  `Papers.arxiv_2304_11544.piObj_nat_circle_isConditionalCoproduct`,
  `Papers.arxiv_2304_11544.piObj_nat_cantorGroup_isConditionalCoproduct`,
  `Papers.arxiv_2304_11544.piObj_nat_multiplicativeReal_isConditionalCoproduct`,
  `Papers.arxiv_2304_11544.lift_natCircle_projZero`,
  `Papers.arxiv_2304_11544.not_exists_morphism_lift_const_id_circle`

## Source correspondence

- `cond-3.tex` (`arXiv:2304.11544v1`, 2023-04-23):
  - `\label{l:JN-finite}` (`cond-3.tex:285-303`):
    `Papers.arxiv_2304_11544.IsConvergentFamily.finite_not_subset_of_isClosedLieKernel`,
    `Papers.arxiv_2304_11544.IsConvergentInAbProLie.finite_not_subset_of_isClosedLieKernel`
  - `\label{t:tychonov}` (`cond-3.tex:191-200`, `cond-3.tex:307-366`):
    `Papers.arxiv_2304_11544.continuousMonoidHom_pi_eq_of_comp_mulSingle_eq`,
    `Papers.arxiv_2304_11544.existsUnique_continuousMonoidHom_pi_of_isConvergentFamily`,
    `Papers.arxiv_2304_11544.piObj_isConditionalCoproductOf`,
    `Papers.arxiv_2304_11544.piObj_isConditionalCoproduct`,
    `Papers.arxiv_2304_11544.piObj_isConditionalCoproductOfSub`,
    `Papers.arxiv_2304_11544.piObj_isConditionalCoproductSub`,
    `Papers.arxiv_2304_11544.piObj_unique_iso_of_isConditionalCoproductOf`,
    `Papers.arxiv_2304_11544.piObj_nonempty_iso_of_isConditionalCoproduct`,
    `Papers.arxiv_2304_11544.piObj_continuousMulEquiv_of_isConditionalCoproductOf`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11544

open CategoryTheory Filter PaperLib TopologicalSpace
open scoped IsMulCommutative Topology

universe v u

section LieKernelFiniteness

/-- If $\psi = (\psi_j)_{j \in J}$ is a convergent family of continuous homomorphisms into `H` and
$N \le H$ is a closed Lie quotient kernel (so $H/N$ has no small subgroups), then
$\{j \in J \mid \psi_j(A_j) \not\subseteq N\}$ is finite. -/
theorem IsConvergentFamily.finite_not_subset_of_isClosedLieKernel {J : Type*} {A : J → Type*}
    {H : Type*} [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    {ψ : ∀ j : J, A j →ₜ* H} (hψ : IsConvergentFamily ψ) {N : Subgroup H}
    (hN : N.IsClosedLieKernel) :
    {j : J | ¬ Set.range (ψ j) ⊆ (N : Set H)}.Finite := by
  have _ : N.Normal := hN.normal
  obtain ⟨V, hV_nhds, hV_nss⟩ := hN.isFiniteDimRealLieGroup.hasNoSmallSubgroups
  let p : H →* (H ⧸ N) := QuotientGroup.mk' N
  have hU_nhds : p ⁻¹' V ∈ 𝓝 (1 : H) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa [p] using hV_nhds)
  refine (hψ.finite_not_subset hU_nhds).subset fun j hj hsub ↦ hj ?_
  let K : Subgroup (H ⧸ N) := ((ψ j).toMonoidHom.range).map p
  have hKV : (K : Set (H ⧸ N)) ⊆ V := by
    rintro _ ⟨x, ⟨a, rfl⟩, rfl⟩
    exact hsub ⟨a, rfl⟩
  have hKbot : K = ⊥ := hV_nss K hKV
  rintro _ ⟨a, rfl⟩
  have hmem : p (ψ j a) ∈ (⊥ : Subgroup (H ⧸ N)) :=
    hKbot ▸ Subgroup.mem_map_of_mem p ⟨a, rfl⟩
  exact (QuotientGroup.eq_one_iff (ψ j a)).mp hmem

/-- For any convergent family `ψ : ∀ j : J, A j ⟶ H` into an abelian pro-Lie group `H` and any
closed Lie quotient kernel $N \in \mathcal{N}(H)$, only finitely many indices $j \in J$ fail to
satisfy $\psi_j(A_j) \subseteq N$. -/
theorem IsConvergentInAbProLie.finite_not_subset_of_isClosedLieKernel {J : Type v}
    {A : J → AbProLieGrpCat.{u}} {H : AbProLieGrpCat.{u}} {ψ : ∀ j : J, A j ⟶ H}
    (hψ : IsConvergentInAbProLie ψ) {N : Subgroup H} (hN : N.IsClosedLieKernel) :
    {j : J | ¬ Set.range (ψ j : A j → H) ⊆ (N : Set H)}.Finite := by
  have hfin := ((isConvergentInAbProLie_iff ψ).mp hψ).finite_not_subset_of_isClosedLieKernel hN
  refine hfin.subset fun j hj hsub ↦ hj ?_
  rintro y ⟨a, rfl⟩
  exact hsub ⟨a, AbProLieGrpCat.toContinuousMonoidHom_apply (ψ j) a⟩

end LieKernelFiniteness

section TychonovTheorem

private lemma listProd_mulSingle_apply {J : Type*} {A : J → Type*} [∀ j, Monoid (A j)]
    [∀ j, TopologicalSpace (A j)] (l : List J) (hl : l.Nodup) (x : ∀ j, A j) (k : J) :
    (l.map fun j ↦ ContinuousMonoidHom.mulSingle A j (x j)).prod k =
      let _ := Classical.propDecidable (k ∈ l)
      if k ∈ l then x k else 1 := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hl.2]
    by_cases hk : k = a
    · subst hk
      have hkt : k ∉ t := hl.1
      rw [ContinuousMonoidHom.mulSingle_apply_same]
      simp [hkt]
    · rw [ContinuousMonoidHom.mulSingle_apply_of_ne A hk, one_mul]
      simp [hk]

/-- **Uniqueness on Cartesian products**: two continuous homomorphisms `ω₁ ω₂ : (∀ j, A j) →ₜ* H`
into a Hausdorff topological monoid `H` agree as soon as their restrictions along every canonical
embedding `ContinuousMonoidHom.mulSingle A j` agree. -/
theorem continuousMonoidHom_pi_eq_of_comp_mulSingle_eq {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Monoid (A j)] [∀ j, TopologicalSpace (A j)] [Monoid H] [TopologicalSpace H]
    [T2Space H] {ω₁ ω₂ : (∀ j : J, A j) →ₜ* H}
    (h : ∀ j : J, ω₁.comp (ContinuousMonoidHom.mulSingle A j) =
      ω₂.comp (ContinuousMonoidHom.mulSingle A j)) :
    ω₁ = ω₂ := by
  classical
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  let trunc : Finset J → ∀ j : J, A j := fun s ↦
    (s.toList.map fun j ↦ ContinuousMonoidHom.mulSingle A j (x j)).prod
  have htrunc_apply : ∀ (s : Finset J) (k : J), trunc s k = if k ∈ s then x k else 1 :=
    fun s k ↦ by
      dsimp [trunc]
      rw [listProd_mulSingle_apply s.toList s.nodup_toList x k]
      simp
  have htrunc_tendsto : Tendsto trunc atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ({k} : Finset J)] with s hs
    have hks : k ∈ s := hs (Finset.mem_singleton_self k)
    rw [htrunc_apply s k, ite_eq_left_iff.mpr fun h ↦ absurd hks h]
  have hω_eq : ∀ s : Finset J, ω₁ (trunc s) = ω₂ (trunc s) := fun s ↦ by
    dsimp [trunc]
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun j _ ↦
      DFunLike.congr_fun (h j) (x j)
  have ht₁ : Tendsto (fun s ↦ ω₁ (trunc s)) atTop (𝓝 (ω₁ x)) :=
    ω₁.continuous_toFun.continuousAt.tendsto.comp htrunc_tendsto
  have ht₂ : Tendsto (fun s ↦ ω₁ (trunc s)) atTop (𝓝 (ω₂ x)) :=
    (ω₂.continuous_toFun.continuousAt.tendsto.comp htrunc_tendsto).congr fun s ↦ (hω_eq s).symm
  exact tendsto_nhds_unique ht₁ ht₂

private noncomputable def quotientApprox {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [IsMulCommutative H] {ψ : ∀ j : J, A j →ₜ* H}
    (hψ : IsConvergentFamily ψ) (N : Subgroup H) [N.Normal] (hN : N.IsClosedLieKernel) :
    (∀ j : J, A j) →ₜ* (H ⧸ N) where
  toFun x :=
    ∏ j ∈ (hψ.finite_not_subset_of_isClosedLieKernel hN).toFinset,
      (QuotientGroup.mk (s := N) (ψ j (x j)) : H ⧸ N)
  map_one' := by simp [QuotientGroup.mk_one]
  map_mul' x y := by
    simp [Pi.mul_apply, map_mul, QuotientGroup.mk_mul, Finset.prod_mul_distrib]
  continuous_toFun :=
    continuous_finsetProd (hψ.finite_not_subset_of_isClosedLieKernel hN).toFinset fun j _ ↦
      QuotientGroup.continuous_mk.comp ((ψ j).continuous_toFun.comp (continuous_apply j))

private lemma quotientApprox_apply {J : Type*} {A : J → Type*} {H : Type*} [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsMulCommutative H] {ψ : ∀ j : J, A j →ₜ* H} (hψ : IsConvergentFamily ψ)
    (N : Subgroup H) [N.Normal] (hN : N.IsClosedLieKernel) (x : ∀ j : J, A j) :
    quotientApprox hψ N hN x =
      ∏ j ∈ (hψ.finite_not_subset_of_isClosedLieKernel hN).toFinset,
        QuotientGroup.mk (s := N) (ψ j (x j)) :=
  rfl

private lemma quotientApprox_compat {J : Type*} {A : J → Type*} {H : Type*} [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsMulCommutative H] {ψ : ∀ j : J, A j →ₜ* H} (hψ : IsConvergentFamily ψ)
    {M N : Subgroup H} [M.Normal] [N.Normal] (hM : M.IsClosedLieKernel)
    (hN : N.IsClosedLieKernel) (hMN : M ≤ N) (x : ∀ j : J, A j) :
    QuotientGroup.map M N (MonoidHom.id H) ((Subgroup.comap_id N).symm ▸ hMN)
        (quotientApprox hψ M hM x) =
      quotientApprox hψ N hN x := by
  let JM : Finset J := (hψ.finite_not_subset_of_isClosedLieKernel hM).toFinset
  let JN : Finset J := (hψ.finite_not_subset_of_isClosedLieKernel hN).toFinset
  have hsub : JN ⊆ JM := fun j hj ↦ by
    rw [Set.Finite.mem_toFinset] at hj ⊢
    exact fun hMsub ↦ hj (hMsub.trans hMN)
  rw [quotientApprox_apply, quotientApprox_apply, map_prod]
  have hterm :
      (fun j ↦ QuotientGroup.map M N (MonoidHom.id H) ((Subgroup.comap_id N).symm ▸ hMN)
        (QuotientGroup.mk (s := M) (ψ j (x j)))) =
      fun j ↦ QuotientGroup.mk (s := N) (ψ j (x j)) :=
    funext fun _ ↦ rfl
  rw [hterm]
  refine (Finset.prod_subset hsub fun j _ hjN ↦ ?_).symm
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hjN
  exact (QuotientGroup.eq_one_iff _).mpr (hjN ⟨x j, rfl⟩)

private lemma quotientApprox_mulSingle {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [IsMulCommutative H] {ψ : ∀ j : J, A j →ₜ* H}
    (hψ : IsConvergentFamily ψ) (N : Subgroup H) [N.Normal] (hN : N.IsClosedLieKernel)
    (j : J) (a : A j) :
    quotientApprox hψ N hN (ContinuousMonoidHom.mulSingle A j a) =
      QuotientGroup.mk (s := N) (ψ j a) := by
  rw [quotientApprox_apply]
  let JN : Finset J := (hψ.finite_not_subset_of_isClosedLieKernel hN).toFinset
  by_cases hj : j ∈ JN
  · have hprod :
        (∏ k ∈ JN,
          (QuotientGroup.mk (s := N)
            (ψ k (ContinuousMonoidHom.mulSingle A j a k)) : H ⧸ N)) =
          QuotientGroup.mk (s := N) (ψ j (ContinuousMonoidHom.mulSingle A j a j)) := by
      refine Finset.prod_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd hj h)
      rw [ContinuousMonoidHom.mulSingle_apply_of_ne A hkj a, map_one, QuotientGroup.mk_one]
    rw [ContinuousMonoidHom.mulSingle_apply_same] at hprod
    exact hprod
  · have hprod1 : (∏ k ∈ JN, QuotientGroup.mk (s := N)
        (ψ k (ContinuousMonoidHom.mulSingle A j a k))) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
      rw [ContinuousMonoidHom.mulSingle_apply_of_ne A hkj a, map_one, QuotientGroup.mk_one]
    have hjN : Set.range (ψ j) ⊆ (N : Set H) := by
      by_contra hnot
      exact hj ((Set.Finite.mem_toFinset _).mpr hnot)
    rw [hprod1, eq_comm, QuotientGroup.eq_one_iff]
    exact hjN ⟨a, rfl⟩

/-- **Existence and uniqueness of convergent product lifts for abelian pro-Lie groups**: given a
convergent family of continuous homomorphisms `ψ : ∀ j : J, A j →ₜ* H` into a commutative pro-Lie
group `H`, there exists a unique continuous homomorphism `ω : (∀ j, A j) →ₜ* H` extending every
`ψ j` along the canonical embedding `ContinuousMonoidHom.mulSingle A j`. -/
theorem existsUnique_continuousMonoidHom_pi_of_isConvergentFamily {J : Type*} {A : J → Type*}
    {H : Type*} [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    [IsMulCommutative H] (hH : TopologicalGroup.IsProLieGroup H) {ψ : ∀ j : J, A j →ₜ* H}
    (hψ : IsConvergentFamily ψ) :
    ∃! ω : (∀ j : J, A j) →ₜ* H,
      ∀ j : J, ω.comp (ContinuousMonoidHom.mulSingle A j) = ψ j := by
  have _ : IsTopologicalGroup H := hH.isTopologicalGroup
  have _ : T2Space H := hH.t2Space
  obtain ⟨ω, hω_lift, _⟩ := hH.liftOfQuotients (quotientApprox hψ)
    (fun {_ _} _ _ hM hN hMN x ↦ quotientApprox_compat hψ hM hN hMN x)
  have hω_comp : ∀ j : J, ω.comp (ContinuousMonoidHom.mulSingle A j) = ψ j := fun j ↦
    ContinuousMonoidHom.ext fun a ↦
      (Subgroup.eq_iff_forall_quotientMk_eq_of_iInf_eq_bot
        (fun N : {N : Subgroup H // N.IsClosedLieKernel} ↦ N.1)
        hH.isProtoLieGroup.iInf_isClosedLieKernel_eq_bot
        (ω (ContinuousMonoidHom.mulSingle A j a)) (ψ j a)).mpr fun ⟨N, hN⟩ ↦ by
          have _ : N.Normal := hN.normal
          rw [hω_lift N hN, quotientApprox_mulSingle]
  refine ⟨ω, hω_comp, fun ω' hω' ↦ ?_⟩
  refine continuousMonoidHom_pi_eq_of_comp_mulSingle_eq fun j ↦ ?_
  rw [hω' j, hω_comp j]

/-- In `AbProLieGrpCat`, the Cartesian product `AbProLieGrpCat.piObj A` equipped with the
canonical coordinate embeddings `AbProLieGrpCat.piEmbedding A` is a conditional coproduct of
`A`. -/
theorem piObj_isConditionalCoproductOf {J : Type v} (A : J → AbProLieGrpCat.{max u v}) :
    IsConditionalCoproductOf A (AbProLieGrpCat.piObj A) (AbProLieGrpCat.piEmbedding A) := by
  rw [isConditionalCoproductOf_iff]
  refine ⟨isConvergentInAbProLie_piEmbedding A, fun H ψ hψ ↦ ?_⟩
  let ψ' : ∀ j : J, A j →ₜ* H := fun j ↦ AbProLieGrpCat.toContinuousMonoidHom (ψ j)
  have hψ' : IsConvergentFamily ψ' := (isConvergentInAbProLie_iff ψ).mp hψ
  obtain ⟨ω₀, hω₀, hω₀_uniq⟩ :=
    existsUnique_continuousMonoidHom_pi_of_isConvergentFamily H.isProLieGroup hψ'
  let ωHom : AbProLieGrpCat.piObj A →ₜ* H :=
    { toFun := fun x ↦ ω₀ x
      map_one' := ω₀.map_one
      map_mul' := ω₀.map_mul
      continuous_toFun := ω₀.continuous_toFun }
  let ω : AbProLieGrpCat.piObj A ⟶ H := AbProLieGrpCat.homMk ωHom
  have hEmbPt : ∀ (j : J) (a : A j),
      (AbProLieGrpCat.piEmbedding A j a : ∀ k : J, A k) =
        ContinuousMonoidHom.mulSingle (fun k ↦ A k) j a := by
    intro j a
    funext k
    by_cases hk : k = j
    · subst hk
      rw [AbProLieGrpCat.piEmbedding_apply_same, ContinuousMonoidHom.mulSingle_apply_same]
    · rw [AbProLieGrpCat.piEmbedding_apply_of_ne A hk,
        ContinuousMonoidHom.mulSingle_apply_of_ne _ hk]
  refine ⟨ω, fun j ↦ AbProLieGrpCat.hom_ext <| ContinuousMonoidHom.ext fun a ↦ ?_,
    fun ω' hω' ↦ ?_⟩
  · rw [AbProLieGrpCat.toContinuousMonoidHom_apply, AbProLieGrpCat.toContinuousMonoidHom_apply,
      AbProLieGrpCat.coe_comp, Function.comp_apply]
    have hω_eval :
        ω (AbProLieGrpCat.piEmbedding A j a) =
          ω₀ (ContinuousMonoidHom.mulSingle (fun k ↦ A k) j a) := by
      have h1 : ω (AbProLieGrpCat.piEmbedding A j a) =
          ωHom (AbProLieGrpCat.piEmbedding A j a) :=
        AbProLieGrpCat.homMk_apply ωHom _
      rw [h1]
      exact congrArg ω₀ (hEmbPt j a)
    have hψ_eval : ω₀ (ContinuousMonoidHom.mulSingle (fun k ↦ A k) j a) = ψ j a := by
      have h2 := DFunLike.congr_fun (hω₀ j) a
      simpa [ψ'] using h2
    exact hω_eval.trans hψ_eval
  · refine AbProLieGrpCat.hom_ext <| ContinuousMonoidHom.ext fun x ↦ ?_
    let f' : (∀ j : J, A j) →ₜ* H :=
      { toFun := fun y ↦ AbProLieGrpCat.toContinuousMonoidHom ω' y
        map_one' := (AbProLieGrpCat.toContinuousMonoidHom ω').map_one
        map_mul' := (AbProLieGrpCat.toContinuousMonoidHom ω').map_mul
        continuous_toFun := (AbProLieGrpCat.toContinuousMonoidHom ω').continuous_toFun }
    have hf' : ∀ j : J,
        f'.comp (ContinuousMonoidHom.mulSingle (fun k ↦ A k) j) = ψ' j := fun j ↦ by
      refine ContinuousMonoidHom.ext fun a ↦ ?_
      have hcomp := congrArg (fun m ↦ m a) (hω' j)
      have hlhs : f' (ContinuousMonoidHom.mulSingle (fun k ↦ A k) j a) =
          (AbProLieGrpCat.piEmbedding A j ≫ ω') a := by
        change AbProLieGrpCat.toContinuousMonoidHom ω'
            (ContinuousMonoidHom.mulSingle (fun k ↦ A k) j a) =
          ω' (AbProLieGrpCat.piEmbedding A j a)
        rw [← hEmbPt j a, AbProLieGrpCat.toContinuousMonoidHom_apply]
      have hrhs : (ψ j) a = ψ' j a := (AbProLieGrpCat.toContinuousMonoidHom_apply (ψ j) a).symm
      exact hlhs.trans (hcomp.trans hrhs)
    have hf'_eq : f' = ω₀ := hω₀_uniq f' hf'
    have hpt : f' x = ω₀ x := DFunLike.congr_fun hf'_eq x
    have h1 : ω' x = f' x := (AbProLieGrpCat.toContinuousMonoidHom_apply ω' x).symm
    have h2 : ω x = ω₀ x := AbProLieGrpCat.homMk_apply ωHom x
    rw [AbProLieGrpCat.toContinuousMonoidHom_apply, AbProLieGrpCat.toContinuousMonoidHom_apply]
    exact h1.trans (hpt.trans h2.symm)

/-- In `AbProLieGrpCat`, the Cartesian product `AbProLieGrpCat.piObj A` is a conditional coproduct
of the family `A`. -/
theorem piObj_isConditionalCoproduct {J : Type v} (A : J → AbProLieGrpCat.{max u v}) :
    IsConditionalCoproduct A (AbProLieGrpCat.piObj A) :=
  (isConditionalCoproduct_iff A (AbProLieGrpCat.piObj A)).mpr
    ⟨AbProLieGrpCat.piEmbedding A, piObj_isConditionalCoproductOf A⟩

/-- The Cartesian product `AbProLieGrpCat.piObj A` satisfies the full-subcategory conditional
coproduct property `IsConditionalCoproductOfSub` inside `TopGrpCat.isAbelianProLieProp`. -/
theorem piObj_isConditionalCoproductOfSub {J : Type v} (A : J → AbProLieGrpCat.{max u v}) :
    IsConditionalCoproductOfSub (P := TopGrpCat.isAbelianProLieProp)
      A (AbProLieGrpCat.piObj A) (AbProLieGrpCat.piEmbedding A) :=
  (isConditionalCoproductOf_iff_sub A (AbProLieGrpCat.piObj A)
    (AbProLieGrpCat.piEmbedding A)).mp (piObj_isConditionalCoproductOf A)

/-- The Cartesian product `AbProLieGrpCat.piObj A` satisfies the full-subcategory conditional
coproduct property `IsConditionalCoproductSub` inside `TopGrpCat.isAbelianProLieProp`. -/
theorem piObj_isConditionalCoproductSub {J : Type v} (A : J → AbProLieGrpCat.{max u v}) :
    IsConditionalCoproductSub (P := TopGrpCat.isAbelianProLieProp)
      A (AbProLieGrpCat.piObj A) :=
  (isConditionalCoproduct_iff_sub A (AbProLieGrpCat.piObj A)).mp
    (piObj_isConditionalCoproduct A)

/-- Uniqueness corollary of Tychonov's conditional coproduct theorem (`\label{t:tychonov}`,
`cond-3.tex:308-309` via Proposition `\label{p:condprodunique}`): any conditional coproduct
`(G, τ)` of `(A j)` in `AbProLieGrpCat` admits a unique isomorphism
`lam : G ≅ AbProLieGrpCat.piObj A` compatible with the canonical product embeddings
`AbProLieGrpCat.piEmbedding A`. -/
theorem piObj_unique_iso_of_isConditionalCoproductOf {J : Type v}
    (A : J → AbProLieGrpCat.{max u v}) {G : AbProLieGrpCat.{max u v}} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOf A G τ) :
    ∃! lam : G ≅ AbProLieGrpCat.piObj A,
      ∀ j : J, τ j ≫ lam.hom = AbProLieGrpCat.piEmbedding A j :=
  isConditionalCoproductOf_unique_iso hG (piObj_isConditionalCoproductOf A)

/-- Existence of a categorical isomorphism `G ≅ AbProLieGrpCat.piObj A` for any conditional
coproduct `G` of `(A j)` in `AbProLieGrpCat` (`\label{t:tychonov}`, `cond-3.tex:308-309`). -/
theorem piObj_nonempty_iso_of_isConditionalCoproduct {J : Type v}
    (A : J → AbProLieGrpCat.{max u v}) {G : AbProLieGrpCat.{max u v}}
    (hG : IsConditionalCoproduct A G) :
    Nonempty (G ≅ AbProLieGrpCat.piObj A) :=
  isConditionalCoproduct_nonempty_iso hG (piObj_isConditionalCoproduct A)

/-- Canonical topological group isomorphism `G ≃ₜ* AbProLieGrpCat.piObj A` induced by any
conditional coproduct `(G, τ)` of `(A j)` in `AbProLieGrpCat` (`\label{t:tychonov}`,
`cond-3.tex:308-309`). -/
noncomputable def piObj_continuousMulEquiv_of_isConditionalCoproductOf {J : Type v}
    (A : J → AbProLieGrpCat.{max u v}) {G : AbProLieGrpCat.{max u v}} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOf A G τ) :
    G ≃ₜ* AbProLieGrpCat.piObj A :=
  conditionalCoproductContinuousMulEquiv hG (piObj_isConditionalCoproductOf A)

end TychonovTheorem

section IntendedDomainWitnessesAndSharpness

private theorem not_exists_continuousMonoidHom_lift_const_id_nat (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G] {x₀ : G} (hx₀ : x₀ ≠ 1) :
    ¬ ∃ ω : (ℕ → G) →ₜ* G,
      ∀ n : ℕ, ω.comp (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ G) n) =
        ContinuousMonoidHom.id G := by
  rintro ⟨ω, hω⟩
  have h_tend_one :
      Tendsto (fun n : ℕ ↦ ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ G) n x₀)
        atTop (𝓝 (1 : ℕ → G)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hkn : k ≠ n := Nat.ne_of_lt hn
    exact (ContinuousMonoidHom.mulSingle_apply_of_ne (fun _ : ℕ ↦ G) hkn x₀).symm
  have ht1 :
      Tendsto (fun n : ℕ ↦ ω (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ G) n x₀))
        atTop (𝓝 (1 : G)) := by
    have ht1' :
        Tendsto (fun n : ℕ ↦ ω (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ G) n x₀))
          atTop (𝓝 (ω 1)) :=
      ω.continuous_toFun.continuousAt.tendsto.comp h_tend_one
    rwa [map_one ω] at ht1'
  have hconst :
      (fun n : ℕ ↦ ω (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ G) n x₀)) =
        fun _ ↦ x₀ := funext fun n ↦
    DFunLike.congr_fun (hω n) x₀
  have ht2 :
      Tendsto (fun n : ℕ ↦ ω (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ G) n x₀))
        atTop (𝓝 x₀) := by
    rw [hconst]
    exact tendsto_const_nhds
  exact hx₀ (tendsto_nhds_unique ht1 ht2).symm

/-- Sharpness counterexample: the convergence hypothesis in
`existsUnique_continuousMonoidHom_pi_of_isConvergentFamily` cannot be omitted. For the
non-convergent constant identity family on `Circle` indexed by `ℕ`, no continuous homomorphism
`ω : (ℕ → Circle) →ₜ* Circle` extends every coordinate embedding `mulSingle _ n` to `id`. -/
theorem not_exists_continuousMonoidHom_lift_const_id_circle :
    ¬ ∃ ω : (ℕ → Circle) →ₜ* Circle,
      ∀ n : ℕ, ω.comp (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ Circle) n) =
        ContinuousMonoidHom.id Circle := by
  have hx₀ : (-1 : Circle) ≠ 1 := by
    intro h
    have hC : (-1 : ℂ) = 1 := congrArg (Subtype.val : Circle → ℂ) h
    norm_num at hC
  exact not_exists_continuousMonoidHom_lift_const_id_nat Circle hx₀

/-- Concrete finiteness witness for closed Lie quotient kernels: on the cutoff family of `Circle`
into `Circle` with the trivial closed Lie kernel `⊥`, the non-kernel index set is finite. -/
theorem finite_not_subset_bot_circle_finCutoff :
    {n : ℕ | ¬ Set.range ((fun k : ℕ ↦
      if k < 3 then ContinuousMonoidHom.id Circle else 1) n) ⊆
        ((⊥ : Subgroup Circle) : Set Circle)}.Finite :=
  isConvergentFamily_finCutoff_circle.finite_not_subset_of_isClosedLieKernel
    (Subgroup.isClosedLieKernel_bot TopologicalGroup.isFiniteDimRealLieGroup_circle)

/-- Intended-domain non-Lie witness: the infinite product `AbProLieGrpCat.natCircle`
(`ℕ → Circle`) is a conditional coproduct of countably many copies of `AbProLieGrpCat.circle`
in `AbProLieGrpCat`. -/
theorem piObj_nat_circle_isConditionalCoproduct :
    IsConditionalCoproduct (fun _ : ℕ ↦ AbProLieGrpCat.circle) AbProLieGrpCat.natCircle :=
  piObj_isConditionalCoproduct fun _ : ℕ ↦ AbProLieGrpCat.circle

/-- Intended-domain profinite witness: the countable product of `AbProLieGrpCat.cantorGroup` is a
conditional coproduct in `AbProLieGrpCat`. -/
theorem piObj_nat_cantorGroup_isConditionalCoproduct :
    IsConditionalCoproduct (fun _ : ℕ ↦ AbProLieGrpCat.cantorGroup)
      (AbProLieGrpCat.piObj fun _ : ℕ ↦ AbProLieGrpCat.cantorGroup) :=
  piObj_isConditionalCoproduct fun _ : ℕ ↦ AbProLieGrpCat.cantorGroup

/-- Intended-domain non-compact witness: the countable product of
`AbProLieGrpCat.multiplicativeReal` is a conditional coproduct in `AbProLieGrpCat`. -/
theorem piObj_nat_multiplicativeReal_isConditionalCoproduct :
    IsConditionalCoproduct (fun _ : ℕ ↦ AbProLieGrpCat.multiplicativeReal)
      (AbProLieGrpCat.piObj fun _ : ℕ ↦ AbProLieGrpCat.multiplicativeReal) :=
  piObj_isConditionalCoproduct fun _ : ℕ ↦ AbProLieGrpCat.multiplicativeReal

/-- Computational sanity check: on the convergent family mapping coordinate `0` of
`ℕ → Circle` identically to `Circle` and all higher coordinates to `1`, the unique lift from
`AbProLieGrpCat.natCircle` to `AbProLieGrpCat.circle` equals the zeroth coordinate projection
`AbProLieGrpCat.piProj _ 0`. -/
theorem lift_natCircle_projZero :
    let ψ : ∀ _ : ℕ, AbProLieGrpCat.circle ⟶ AbProLieGrpCat.circle := fun n ↦
      if n = 0 then 𝟙 AbProLieGrpCat.circle
      else AbProLieGrpCat.homMk (1 : ↑AbProLieGrpCat.circle →ₜ* ↑AbProLieGrpCat.circle)
    ∃ ω : AbProLieGrpCat.natCircle ⟶ AbProLieGrpCat.circle,
      (∀ n : ℕ,
        AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n ≫ ω = ψ n) ∧
        ω = AbProLieGrpCat.piProj (fun _ : ℕ ↦ AbProLieGrpCat.circle) 0 := by
  classical
  intro ψ
  have hconv : IsConvergentInAbProLie ψ := by
    rw [isConvergentInAbProLie_iff, isConvergentFamily_iff]
    intro U hU
    refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
    by_contra hn0
    have hne : n ≠ 0 := hn0
    refine hn ?_
    have hψn : ψ n =
        AbProLieGrpCat.homMk (1 : ↑AbProLieGrpCat.circle →ₜ* ↑AbProLieGrpCat.circle) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rintro _ ⟨a, rfl⟩
    rw [hψn, AbProLieGrpCat.toContinuousMonoidHom_homMk]
    exact mem_of_mem_nhds hU
  have hcond := (isConditionalCoproductOf_iff _ _ _).mp
    (piObj_isConditionalCoproductOf (fun _ : ℕ ↦ AbProLieGrpCat.circle))
  obtain ⟨ω, hω, huniq⟩ := hcond.2 AbProLieGrpCat.circle ψ hconv
  refine ⟨ω, hω, ?_⟩
  refine (huniq (AbProLieGrpCat.piProj (fun _ : ℕ ↦ AbProLieGrpCat.circle) 0) fun n ↦ ?_).symm
  by_cases hn : n = 0
  · subst hn
    have hψ0 : ψ 0 = 𝟙 AbProLieGrpCat.circle := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hψ0, AbProLieGrpCat.piEmbedding_comp_piProj_same]
  · have hψn : ψ n =
        AbProLieGrpCat.homMk (1 : ↑AbProLieGrpCat.circle →ₜ* ↑AbProLieGrpCat.circle) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hn
    rw [hψn, AbProLieGrpCat.piEmbedding_comp_piProj_of_ne
      (fun _ : ℕ ↦ AbProLieGrpCat.circle) (Ne.symm hn)]

/-- Categorical sharpness witness: no morphism
`ω : AbProLieGrpCat.natCircle ⟶ AbProLieGrpCat.circle` in `AbProLieGrpCat` satisfies
`AbProLieGrpCat.piEmbedding _ n ≫ ω = 𝟙 AbProLieGrpCat.circle` for every `n : ℕ`. -/
theorem not_exists_morphism_lift_const_id_circle :
    ¬ ∃ ω : AbProLieGrpCat.natCircle ⟶ AbProLieGrpCat.circle,
      ∀ n : ℕ,
        AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n ≫ ω =
          𝟙 AbProLieGrpCat.circle := by
  have _ : T2Space ↑AbProLieGrpCat.circle := AbProLieGrpCat.circle.isProLieGroup.t2Space
  let x₀ : ↑AbProLieGrpCat.circle := (-1 : Circle)
  have hx₀ : x₀ ≠ 1 := by
    intro h
    have h1 : (-1 : Circle) = 1 := h
    have hC : (-1 : ℂ) = 1 := congrArg (Subtype.val : Circle → ℂ) h1
    norm_num at hC
  rintro ⟨ω, hω⟩
  refine not_exists_continuousMonoidHom_lift_const_id_nat (↑AbProLieGrpCat.circle) hx₀ ?_
  let ω₀ : (ℕ → ↑AbProLieGrpCat.circle) →ₜ* ↑AbProLieGrpCat.circle :=
    { toFun := fun x ↦ AbProLieGrpCat.toContinuousMonoidHom ω x
      map_one' := (AbProLieGrpCat.toContinuousMonoidHom ω).map_one
      map_mul' := (AbProLieGrpCat.toContinuousMonoidHom ω).map_mul
      continuous_toFun := (AbProLieGrpCat.toContinuousMonoidHom ω).continuous_toFun }
  refine ⟨ω₀, fun n ↦ ContinuousMonoidHom.ext fun a ↦ ?_⟩
  have hpt :
      (AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n a :
        ∀ _ : ℕ, ↑AbProLieGrpCat.circle) =
      ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ ↑AbProLieGrpCat.circle) n a := by
    funext k
    by_cases hk : k = n
    · subst hk
      rw [AbProLieGrpCat.piEmbedding_apply_same, ContinuousMonoidHom.mulSingle_apply_same]
    · rw [AbProLieGrpCat.piEmbedding_apply_of_ne _ hk,
        ContinuousMonoidHom.mulSingle_apply_of_ne _ hk]
  have hcomp := congrArg (fun f ↦ f a) (hω n)
  change (AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n ≫ ω) a = a at hcomp
  have hx :
      ω₀ (ContinuousMonoidHom.mulSingle (fun _ : ℕ ↦ ↑AbProLieGrpCat.circle) n a) =
        ω₀ (AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n a :
          ∀ _ : ℕ, ↑AbProLieGrpCat.circle) :=
    congrArg ω₀ hpt.symm
  have hy :
      ω₀ (AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n a :
        ∀ _ : ℕ, ↑AbProLieGrpCat.circle) =
        (AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n ≫ ω) a := by
    let p : ↑AbProLieGrpCat.natCircle :=
      AbProLieGrpCat.piEmbedding (fun _ : ℕ ↦ AbProLieGrpCat.circle) n a
    change AbProLieGrpCat.toContinuousMonoidHom ω p = ω p
    exact AbProLieGrpCat.toContinuousMonoidHom_apply ω p
  exact hx.trans (hy.trans hcomp)

end IntendedDomainWitnessesAndSharpness

end Papers.arxiv_2304_11544
