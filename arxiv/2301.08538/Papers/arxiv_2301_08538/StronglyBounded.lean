module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2301_08538.OrderBounds
public import Papers.arxiv_2301_08538.Preliminaries

/-!
# Modules over Join-Semilattices with Bottom and Finite Presentation

This file formalizes the module-theoretic results of Section 2 ("Modules over strongly bounded
posets") of Hyry and Klemetti, *Finite presentation of finitely determined modules*
(`arXiv:2301.08538`), together with unconditional proofs under standard Lean axioms of the two
foundational theorems cited from Hyry and Klemetti, *Generalized persistence and graded structures*
(2022): $\hat{S}$-presentation of $S$-determined modules and the equivalence between finite
presentation and pointwise finite presentation plus finite $S$-determinacy.

As established in `Papers.arxiv_2301_08538.OrderBounds`, the sharp order-theoretic setting in
which every finite subset possesses a least upper bound (unique minimal upper bound together with
mub-completeness) is a join-semilattice with least element (`[SemilatticeSup C] [OrderBot C]`).
Over any commutative ring $R$ and join-semilattice with bottom $\mathcal{C}$, we construct the
canonical natural transformation
$$T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \longrightarrow M$$
sending $c \in \mathcal{C}$ to $M(\alpha_S(c) \le c)$, prove the three-way encoding characterization
for finite subsets $S \subseteq \mathcal{C}$, prove unconditionally that every $S$-determined module
is $\hat{S}$-presented, and prove unconditionally that an $R\mathcal{C}$-module is finitely
presented if and only if it is pointwise finitely presented and $S$-determined for some finite
subset $S \subseteq \mathcal{C}$.

## Main declarations

* `Papers.arxiv_2301_08538.isEncodedBy_retraction_iff`: Retraction encoding characterization over
  an arbitrary poset: a retraction functor $r \colon \mathcal{C} \to T$ onto a subposet
  $T \subseteq \mathcal{C}$ encodes $M$ if and only if
  $\mathrm{res}_r \mathrm{res}_T M \cong M$.
* `Papers.arxiv_2301_08538.alphaNatTrans`, `Papers.arxiv_2301_08538.alphaNatTransIso`:
  The canonical natural transformation
  $T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \to M$ with component
  $M(\alpha_S(c) \le c)$ at $c$, and its promoted natural isomorphism for $S$-determined modules.
* `Papers.arxiv_2301_08538.isSPresented_hatSet_of_isSDetermined`,
  `Papers.arxiv_2301_08538.isSPresented_hatSet_hatSet_of_isSDetermined`:
  Every $S$-determined $R\mathcal{C}$-module for finite $S$ is $\hat{S}$-presented (and
  $\hat{\hat{S}}$-presented).
* `Papers.arxiv_2301_08538.forall_inter_Iic_iff_isIso_alphaNatTrans`,
  `Papers.arxiv_2301_08538.isIso_alphaNatTrans_iff_forall_inter_Iic`,
  `Papers.arxiv_2301_08538.isIso_alphaNatTrans_iff_isEncodedBy_alphaFunctor`,
  `Papers.arxiv_2301_08538.forall_inter_Iic_iff_isEncodedBy_alphaFunctor`,
  `Papers.arxiv_2301_08538.sDetermined_tfae`:
  Equivalence of downset-intersection transition isomorphisms, invertibility of $T_{\alpha}$, and
  encoding by $\alpha_S$.
* `Papers.arxiv_2301_08538.isSDetermined_iff_forall_inter_Iic_of_bot_mem`,
  `Papers.arxiv_2301_08538.isSDetermined_iff_isEncodedBy_alphaFunctor_of_bot_mem`,
  `Papers.arxiv_2301_08538.isSDetermined_iff_modSupp_subset_and_isEncodedBy_alphaFunctor`,
  `Papers.arxiv_2301_08538.isSDetermined_iff_isEncodedBy_of_tildeSet_eq_self`:
  Characterizations of $S$-determinacy when $\bot \in S$, for general finite subsets $S$, and for
  subsets closed under $\tilde{S}$.
* `Papers.arxiv_2301_08538.IsFinitelyPresentedMod.exists_finite_isSDetermined`,
  `Papers.arxiv_2301_08538.isFinitelyPresentedMod_of_isPointwiseFP_of_isSDetermined`,
  `Papers.arxiv_2301_08538.isFinitelyPresentedMod_iff_isPointwiseFP_and_exists_isSDetermined`:
  Equivalence of finite presentation with pointwise finite presentation plus finite
  $S$-determinacy.

## Source correspondence

* Section 2, lines 283–290: `alphaNatTrans`, `alphaNatTrans_def`, `alphaNatTrans_app`.
* Section 2, Theorem 2.5 (`\label{S-det_luo_1}`, lines 294–324): `sDetermined_tfae`,
  `forall_inter_Iic_iff_isIso_alphaNatTrans`, `isIso_alphaNatTrans_iff_forall_inter_Iic`,
  `isIso_alphaNatTrans_iff_isEncodedBy_alphaFunctor`,
  `forall_inter_Iic_iff_isEncodedBy_alphaFunctor`,
  `isSDetermined_iff_forall_inter_Iic_of_bot_mem`,
  `isSDetermined_iff_isEncodedBy_alphaFunctor_of_bot_mem`,
  `isSDetermined_iff_modSupp_subset_and_isEncodedBy_alphaFunctor`.
* Section 2, line 308 (`[Hyry, p. 25, Cor. 4.13]`): `isSPresented_hatSet_of_isSDetermined`,
  `isSPresented_hatSet_hatSet_of_isSDetermined`.
* Section 4, Remark 4.1 (`\label{aar_maar_kuvailu}`, general poset retraction form):
  `isEncodedBy_retraction_iff`.
* Section 4, line 702 (`[Hyry, p. 25, Thm. 4.15]`):
  `IsFinitelyPresentedMod.exists_finite_isSDetermined`,
  `isFinitelyPresentedMod_of_isPointwiseFP_of_isSDetermined`,
  `isFinitelyPresentedMod_iff_isPointwiseFP_and_exists_isSDetermined`.

## Formalization Notes

* See `Papers.arxiv_2301_08538.OrderBounds` regarding the Section 2 order-theoretic hypothesis
  (`arXiv:2301.08538v1`, line 214): all results of Section 2 are proved over `[SemilatticeSup C]`
  `[OrderBot C]`, the sharp setting where every finite subset has a least upper bound.
-/

@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### Retraction encodings over posets and support when $\bot \in S$ -/

section RetractionEncoding

variable {R : Type u} [CommRing R] {P : Type v} [PartialOrder P]

/-- Let $T \subseteq P$ be a subposet and $r \colon P \to T$ a poset functor that restricts to the
identity on $T$ ($r(t) = t$ for all $t \in T$). If $\mathrm{res}_r N \cong M$, then $N$ is
naturally isomorphic to $\mathrm{res}_T M$. -/
noncomputable def isoResSubposetOfRetraction {T : Set P} (r : P ⥤ ↥T)
    (hr : ∀ t : ↥T, r.obj t.1 = t) {N : ↥T ⥤ ModuleCat.{max v u} R}
    {M : P ⥤ ModuleCat.{max v u} R} (e : (resMod R r).obj N ≅ M) :
    N ≅ (resSubposet R T).obj M :=
  let e₀ : N ≅ (resSubposet R T).obj ((resMod R r).obj N) :=
    NatIso.ofComponents
      (fun t ↦ N.mapIso (eqToIso (hr t).symm))
      (fun {t₁ t₂} f ↦ by
        change N.map f ≫ N.map (eqToHom (hr t₂).symm) =
          N.map (eqToHom (hr t₁).symm) ≫ N.map (r.map (homOfLE f.le))
        rw [← N.map_comp, ← N.map_comp]
        exact congrArg N.map (Subsingleton.elim _ _))
  e₀ ≪≫ (resSubposet R T).mapIso e

/-- A poset retraction $r \colon P \to T$ onto $T \subseteq P$ ($r(t) = t$ for all $t \in T$)
encodes an $RP$-module $M$ if and only if $\mathrm{res}_r \mathrm{res}_T M \cong M$. -/
theorem isEncodedBy_retraction_iff {T : Set P} (r : P ⥤ ↥T)
    (hr : ∀ t : ↥T, r.obj t.1 = t) (M : P ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy r M ↔ Nonempty ((resMod R r).obj ((resSubposet R T).obj M) ≅ M) := by
  rw [isEncodedBy_iff]
  refine ⟨fun ⟨N, ⟨e⟩⟩ ↦ ⟨(resMod R r).mapIso (isoResSubposetOfRetraction r hr e).symm ≪≫ e⟩,
    fun ⟨e⟩ ↦ ⟨(resSubposet R T).obj M, ⟨e⟩⟩⟩

end RetractionEncoding

section BotMemSDetermined

variable {R : Type u} [CommRing R] {P : Type v} [PartialOrder P] [OrderBot P]

/-- If $\bot \in S$, the upset generated by $S$ is the entire poset. -/
theorem upset_eq_univ_of_bot_mem {S : Set P} (hbot : (⊥ : P) ∈ S) :
    upset S = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ mem_upset_iff.mpr ⟨⊥, hbot, bot_le⟩

/-- Over a poset with least element $\bot$, if $\bot \in S$, an $RP$-module $M$ is $S$-determined
if and only if every morphism $M(c \le d)$ with $S \cap {\downarrow} c = S \cap {\downarrow} d$ is
an isomorphism. -/
theorem isSDetermined_iff_forall_inter_Iic_of_bot_mem {S : Set P} (hbot : (⊥ : P) ∈ S)
    (M : P ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔
      ∀ ⦃c d : P⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)) := by
  rw [isSDetermined_iff, upset_eq_univ_of_bot_mem hbot]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.subset_univ _, h⟩⟩

/-- Adjoining $\bot$ to $S$ makes $S$-determinacy equivalent to the transition-isomorphism condition
for $S$: $\mathrm{IsSDetermined}\,(S \cup \{\bot\})\,M$ holds if and only if $M(c \le d)$ is an
isomorphism whenever $S \cap {\downarrow} c = S \cap {\downarrow} d$. -/
theorem isSDetermined_insert_bot_iff (S : Set P) (M : P ⥤ ModuleCat.{max v u} R) :
    IsSDetermined (insert (⊥ : P) S) M ↔
      ∀ ⦃c d : P⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)) := by
  rw [isSDetermined_iff_forall_inter_Iic_of_bot_mem (Set.mem_insert ⊥ S)]
  have hinter : ∀ x : P, insert (⊥ : P) S ∩ Set.Iic x = insert (⊥ : P) (S ∩ Set.Iic x) := by
    intro x
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iic]
    exact ⟨fun ⟨hy, hle⟩ ↦ hy.elim Or.inl fun hyS ↦ Or.inr ⟨hyS, hle⟩,
      fun hy ↦ hy.elim (fun hyb ↦ ⟨Or.inl hyb, hyb ▸ bot_le⟩) fun ⟨hyS, hle⟩ ↦ ⟨Or.inr hyS, hle⟩⟩
  refine ⟨fun h c d hcd hEq ↦ h hcd ?_, fun h c d hcd hEq ↦ h hcd ?_⟩
  · rw [hinter c, hinter d, hEq]
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor <;> intro hy
    · by_cases hyb : y = ⊥
      · exact ⟨hy.1, hyb ▸ bot_le⟩
      · have hy' : y ∈ insert (⊥ : P) S ∩ Set.Iic c := ⟨Or.inr hy.1, Set.mem_Iic.mpr hy.2⟩
        rw [hEq] at hy'
        exact ⟨hy.1, Set.mem_Iic.mp hy'.2⟩
    · by_cases hyb : y = ⊥
      · exact ⟨hy.1, hyb ▸ bot_le⟩
      · have hy' : y ∈ insert (⊥ : P) S ∩ Set.Iic d := ⟨Or.inr hy.1, Set.mem_Iic.mpr hy.2⟩
        rw [← hEq] at hy'
        exact ⟨hy.1, Set.mem_Iic.mp hy'.2⟩

end BotMemSDetermined

/-! ### $\hat{S}$-presentation of $S$-determined modules and the transformation $T_{\alpha}$ -/

section StronglyBoundedEncoding

variable {R : Type u} [CommRing R] {C : Type v} [SemilatticeSup C] [OrderBot C]

/-- Over a join-semilattice with bottom, every $S$-determined $R\mathcal{C}$-module for a finite
subset $S \subseteq \mathcal{C}$ is $\hat{S}$-presented. -/
theorem isSPresented_hatSet_of_isSDetermined {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) :
    IsSPresented (hatSet S) M := by
  rw [isSPresented_iff_isIso_subposetCounit]
  have : ∀ c : C, IsIso ((canonicalMuSubposet (hatSet S) M).app c) := fun c ↦ by
    let F : {t : C // t ∈ hatSet S ∧ t ≤ c} ⥤ ModuleCat.{max v u} R :=
      subposetIicIncl (hatSet S) c ⋙ (resSubposet R (hatSet S)).obj M
    rcases (S ∩ Set.Iic c).eq_empty_or_nonempty with hemp | hne
    · have hc_not : c ∉ upset S := by
        rintro ⟨s, hs, hsc⟩
        have hmem : s ∈ S ∩ Set.Iic c := ⟨hs, Set.mem_Iic.mpr hsc⟩
        rw [hemp] at hmem
        exact hmem
      have hZeroM : Limits.IsZero (M.obj c) :=
        notMem_modSupp_iff.mp fun hc ↦ hc_not (((isSDetermined_iff S M).mp hM).1 hc)
      have hEmpty : IsEmpty {t : C // t ∈ hatSet S ∧ t ≤ c} :=
        ⟨fun ⟨t, ht, htc⟩ ↦ by
          rcases mem_hatSet_iff_exists_mub.mp ht with ⟨S', hS', hsub, ⟨s, hs'⟩, rfl⟩
          have hmem : s ∈ S ∩ Set.Iic c :=
            ⟨hsub hs', Set.mem_Iic.mpr ((le_mub hS' hs').trans htc)⟩
          rw [hemp] at hmem
          exact hmem⟩
      have hZeroColim : Limits.IsZero (colimit F) :=
        (Limits.IsZero.iff_id_eq_zero (colimit F)).mpr (colimit.hom_ext fun j ↦ isEmptyElim j)
      have hZeroInd :
          Limits.IsZero
            (((indSubposet R (hatSet S)).obj ((resSubposet R (hatSet S)).obj M)).obj c) :=
        hZeroColim.of_iso
          (indSubposetObjIsoColimit (hatSet S) ((resSubposet R (hatSet S)).obj M) c)
      exact ⟨0, hZeroInd.eq_of_src _ _, hZeroM.eq_of_src _ _⟩
    · let t₀ : {t : C // t ∈ hatSet S ∧ t ≤ c} :=
        ⟨alphaVal S hS c, alphaVal_mem_hatSet_of_nonempty hS hne, alphaVal_le hS c⟩
      let hTerm : Limits.IsTerminal t₀ :=
        Limits.IsTerminal.ofUniqueHom
          (fun t ↦ homOfLE <| by
            have ht : t.1 ∈ hatSet S ∩ Set.Iic c := ⟨t.2.1, Set.mem_Iic.mpr t.2.2⟩
            rw [← hatSet_inter_Iic_alphaVal hS c] at ht
            exact Set.mem_Iic.mp ht.2)
          (fun _ _ ↦ Subsingleton.elim _ _)
      have : IsIso (colimit.ι F t₀) :=
        (colimit.isColimit F).isIso_ι_app_of_isTerminal t₀ hTerm
      have : IsIso (M.map (homOfLE t₀.2.2)) :=
        ((isSDetermined_iff S M).mp hM).2 (alphaVal_le hS c) (inter_Iic_alphaVal hS c)
      have hfac :
          (colimit.ι F t₀ ≫
              (indSubposetObjIsoColimit (hatSet S) ((resSubposet R (hatSet S)).obj M) c).inv) ≫
            (canonicalMuSubposet (hatSet S) M).app c = M.map (homOfLE t₀.2.2) := by
        rw [Category.assoc, ι_indSubposetObjIsoColimit_inv_canonicalMuSubposet]
      exact IsIso.of_isIso_fac_left hfac
  exact NatIso.isIso_of_isIso_app (canonicalMuSubposet (hatSet S) M)

/-- Over a join-semilattice with bottom, every $S$-determined $R\mathcal{C}$-module for a finite
subset $S \subseteq \mathcal{C}$ is $\hat{\hat{S}}$-presented. -/
theorem isSPresented_hatSet_hatSet_of_isSDetermined {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) :
    IsSPresented (hatSet (hatSet S)) M := by
  rw [hatSet_hatSet hS]
  exact isSPresented_hatSet_of_isSDetermined hS hM

/-- If $M(c \le d)$ is an isomorphism whenever $S \cap {\downarrow} c = S \cap {\downarrow} d$ for a
finite subset $S \subseteq \mathcal{C}$, then $M$ is $\tilde{S}$-presented. -/
theorem isSPresented_tildeSet_of_forall_inter_Iic {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R}
    (h : ∀ ⦃c d : C⦄ (hcd : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE hcd))) :
    IsSPresented (tildeSet S) M := by
  rw [← hatSet_insert_bot]
  exact isSPresented_hatSet_of_isSDetermined (hS.insert ⊥)
    ((isSDetermined_insert_bot_iff S M).mpr h)

/-- Over a join-semilattice with bottom, replacing a finite subset $S$ by $\hat{S}$ preserves
$S$-determinacy. -/
theorem isSDetermined_hatSet_iff {S : Set C} (hS : S.Finite) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined (hatSet S) M ↔ IsSDetermined S M := by
  refine ⟨fun hM ↦ (isSDetermined_iff S M).mpr ⟨?_, fun c d hcd hEq ↦ ?_⟩,
    IsSDetermined.mono self_subset_hatSet⟩
  · refine ((isSDetermined_iff (hatSet S) M).mp hM).1.trans fun c hc ↦ ?_
    rcases mem_upset_iff.mp hc with ⟨t, ht, htc⟩
    rcases mem_hatSet_iff_exists_mub.mp ht with ⟨S', hS', hsub, ⟨s, hs'⟩, rfl⟩
    exact mem_upset_iff.mpr ⟨s, hsub hs', (le_mub hS' hs').trans htc⟩
  · refine ((isSDetermined_iff (hatSet S) M).mp hM).2 hcd ?_
    rw [← alphaVal_eq_iff_inter_Iic_eq (hatSet_finite hS), alphaVal_hatSet hS]
    exact inter_Iic_eq_imp_alphaVal_eq hS hEq

/-- The canonical natural transformation
$T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \to M$ whose component at
$c \in \mathcal{C}$ is $M(\alpha_S(c) \le c) \colon M(\alpha_S(c)) \to M(c)$. -/
noncomputable def alphaNatTrans {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    (resMod R (alphaFunctor S hS)).obj ((resSubposet R (tildeSet S)).obj M) ⟶ M where
  app c := M.map (homOfLE (alphaVal_le hS c))
  naturality {c₁ c₂} f := by
    change M.map (homOfLE (monotone_alphaVal hS f.le)) ≫ M.map (homOfLE (alphaVal_le hS c₂)) =
      M.map (homOfLE (alphaVal_le hS c₁)) ≫ M.map f
    rw [← M.map_comp, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

/-- Explicit component-function formula for `alphaNatTrans`. -/
theorem alphaNatTrans_def {S : Set C} (hS : S.Finite) (M : C ⥤ ModuleCat.{max v u} R) :
    (alphaNatTrans hS M).app = fun c ↦ M.map (homOfLE (alphaVal_le hS c)) := rfl

/-- Component evaluation of `alphaNatTrans` at $c \in \mathcal{C}$. -/
theorem alphaNatTrans_app {S : Set C} (hS : S.Finite) (M : C ⥤ ModuleCat.{max v u} R) (c : C) :
    (alphaNatTrans hS M).app c = M.map (homOfLE (alphaVal_le hS c)) := rfl

/-- `alphaFunctor S hS` fixes every element of $\tilde{S}$. -/
theorem alphaFunctor_obj_eq_self {S : Set C} (hS : S.Finite) (t : ↥(tildeSet S)) :
    (alphaFunctor S hS).obj t.1 = t := by
  ext1
  rw [alphaFunctor_obj, coe_alphaHom_apply]
  exact alphaVal_eq_self_of_mem_tildeSet hS t.2

/-- Encoding by `alphaFunctor S hS` is equivalent to the existence of a natural isomorphism
$\mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \cong M$. -/
theorem isEncodedBy_alphaFunctor_iff_nonempty_iso {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy (alphaFunctor S hS) M ↔
      Nonempty ((resMod R (alphaFunctor S hS)).obj ((resSubposet R (tildeSet S)).obj M) ≅ M) :=
  isEncodedBy_retraction_iff (alphaFunctor S hS) (alphaFunctor_obj_eq_self hS) M

private theorem forall_inter_Iic_of_isEncodedBy_alphaFunctor {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hEnc : IsEncodedBy (alphaFunctor S hS) M) :
    ∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)) := by
  rcases (isEncodedBy_iff (alphaFunctor S hS) M).mp hEnc with ⟨N, ⟨e⟩⟩
  intro c d hcd hEq
  have hαObj : (alphaFunctor S hS).obj c = (alphaFunctor S hS).obj d := by
    ext1
    rw [alphaFunctor_obj, alphaFunctor_obj, coe_alphaHom_apply, coe_alphaHom_apply]
    exact inter_Iic_eq_imp_alphaVal_eq hS hEq
  have hMapEq : (alphaFunctor S hS).map (homOfLE hcd) = eqToHom hαObj :=
    Subsingleton.elim _ _
  have : IsIso (((resMod R (alphaFunctor S hS)).obj N).map (homOfLE hcd)) := by
    rw [resMod_obj_map, hMapEq]
    infer_instance
  have hcomm :
      M.map (homOfLE hcd) =
        e.inv.app c ≫ ((resMod R (alphaFunctor S hS)).obj N).map (homOfLE hcd) ≫ e.hom.app d := by
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [hcomm]
  infer_instance

private theorem isIso_alphaNatTrans_of_forall_inter_Iic {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R}
    (h : ∀ ⦃c d : C⦄ (hcd : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE hcd))) :
    IsIso (alphaNatTrans hS M) := by
  have : ∀ c : C, IsIso ((alphaNatTrans hS M).app c) := fun c ↦ by
    rw [alphaNatTrans_app]
    exact h (alphaVal_le hS c) (inter_Iic_alphaVal hS c)
  exact NatIso.isIso_of_isIso_app (alphaNatTrans hS M)

/-- For a finite subset $S \subseteq \mathcal{C}$ of a join-semilattice with bottom, every
transition morphism $M(c \le d)$ with $S \cap {\downarrow} c = S \cap {\downarrow} d$ is an
isomorphism if and only if $T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \to M$
is an isomorphism. -/
theorem forall_inter_Iic_iff_isIso_alphaNatTrans {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    (∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h))) ↔
      IsIso (alphaNatTrans hS M) :=
  ⟨isIso_alphaNatTrans_of_forall_inter_Iic hS, fun _ ↦
    forall_inter_Iic_of_isEncodedBy_alphaFunctor hS
      ((isEncodedBy_iff (alphaFunctor S hS) M).mpr
        ⟨(resSubposet R (tildeSet S)).obj M, ⟨asIso (alphaNatTrans hS M)⟩⟩)⟩

/-- Symmetric form of `forall_inter_Iic_iff_isIso_alphaNatTrans` with `IsIso (alphaNatTrans hS M)`
on the left-hand side. -/
theorem isIso_alphaNatTrans_iff_forall_inter_Iic {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsIso (alphaNatTrans hS M) ↔
      ∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)) :=
  (forall_inter_Iic_iff_isIso_alphaNatTrans hS M).symm

/-- For a finite subset $S \subseteq \mathcal{C}$ of a join-semilattice with bottom, the natural
transformation $T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \to M$ is an
isomorphism if and only if $\alpha_S$ is an encoding of $M$. -/
theorem isIso_alphaNatTrans_iff_isEncodedBy_alphaFunctor {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsIso (alphaNatTrans hS M) ↔ IsEncodedBy (alphaFunctor S hS) M :=
  ⟨fun _ ↦ (isEncodedBy_iff (alphaFunctor S hS) M).mpr
    ⟨(resSubposet R (tildeSet S)).obj M, ⟨asIso (alphaNatTrans hS M)⟩⟩,
    fun hEnc ↦ isIso_alphaNatTrans_of_forall_inter_Iic hS
      (forall_inter_Iic_of_isEncodedBy_alphaFunctor hS hEnc)⟩

/-- For a finite subset $S \subseteq \mathcal{C}$ of a join-semilattice with bottom, every
transition morphism $M(c \le d)$ with $S \cap {\downarrow} c = S \cap {\downarrow} d$ is an
isomorphism if and only if $\alpha_S$ is an encoding of $M$. -/
theorem forall_inter_Iic_iff_isEncodedBy_alphaFunctor {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    (∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h))) ↔
      IsEncodedBy (alphaFunctor S hS) M :=
  (forall_inter_Iic_iff_isIso_alphaNatTrans hS M).trans
    (isIso_alphaNatTrans_iff_isEncodedBy_alphaFunctor hS M)

/-- Three-way equivalence for a finite subset $S \subseteq \mathcal{C}$ of a join-semilattice with
bottom and an $R\mathcal{C}$-module $M$:
1. For all $c \le d$ in $\mathcal{C}$, $S \cap {\downarrow} c = S \cap {\downarrow} d$ implies
   $M(c \le d)$ is an isomorphism;
2. $T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \to M$ is an isomorphism;
3. $\alpha_S$ is an encoding of $M$. -/
theorem sDetermined_tfae {S : Set C} (hS : S.Finite) (M : C ⥤ ModuleCat.{max v u} R) :
    [∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)),
     IsIso (alphaNatTrans hS M),
     IsEncodedBy (alphaFunctor S hS) M].TFAE := by
  refine List.tfae_of_forall (b := IsIso (alphaNatTrans hS M)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact forall_inter_Iic_iff_isIso_alphaNatTrans hS M
  · exact Iff.rfl
  · exact (isIso_alphaNatTrans_iff_isEncodedBy_alphaFunctor hS M).symm

/-- For any finite subset $S \subseteq \mathcal{C}$ of a join-semilattice with bottom, $M$ is
$S$-determined if and only if $\mathrm{Supp}(M) \subseteq {\uparrow} S$ and $T_{\alpha}$ is an
isomorphism. -/
theorem isSDetermined_iff_modSupp_subset_and_isIso_alphaNatTrans {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ modSupp M ⊆ upset S ∧ IsIso (alphaNatTrans hS M) := by
  rw [isSDetermined_iff, forall_inter_Iic_iff_isIso_alphaNatTrans hS M]

/-- For any finite subset $S \subseteq \mathcal{C}$ of a join-semilattice with bottom, $M$ is
$S$-determined if and only if $\mathrm{Supp}(M) \subseteq {\uparrow} S$ and $\alpha_S$ is an
encoding of $M$. -/
theorem isSDetermined_iff_modSupp_subset_and_isEncodedBy_alphaFunctor {S : Set C} (hS : S.Finite)
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ modSupp M ⊆ upset S ∧ IsEncodedBy (alphaFunctor S hS) M := by
  rw [isSDetermined_iff, forall_inter_Iic_iff_isEncodedBy_alphaFunctor hS M]

/-- If $M$ is $S$-determined for a finite subset $S \subseteq \mathcal{C}$, then
$T_{\alpha} \colon \mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \to M$ is an isomorphism. -/
theorem IsSDetermined.isIso_alphaNatTrans {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) :
    IsIso (alphaNatTrans hS M) :=
  ((isSDetermined_iff_modSupp_subset_and_isIso_alphaNatTrans hS M).mp hM).2

/-- If $M$ is $S$-determined for a finite subset $S \subseteq \mathcal{C}$, then $\alpha_S$ is an
encoding of $M$. -/
theorem IsSDetermined.isEncodedBy_alphaFunctor {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) :
    IsEncodedBy (alphaFunctor S hS) M :=
  ((isSDetermined_iff_modSupp_subset_and_isEncodedBy_alphaFunctor hS M).mp hM).2

/-- The natural isomorphism $\mathrm{res}_{\alpha}\mathrm{res}_{\tilde{S}} M \cong M$ induced by
$T_{\alpha}$ for an $S$-determined module $M$ with $S$ finite. -/
noncomputable def alphaNatTransIso {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) :
    (resMod R (alphaFunctor S hS)).obj ((resSubposet R (tildeSet S)).obj M) ≅ M :=
  have := hM.isIso_alphaNatTrans hS
  asIso (alphaNatTrans hS M)

/-- Forward morphism of `alphaNatTransIso` equals `alphaNatTrans`. -/
theorem alphaNatTransIso_hom {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) :
    (alphaNatTransIso hS hM).hom = alphaNatTrans hS M := rfl

/-- Component evaluation of the forward morphism of `alphaNatTransIso` at $c \in \mathcal{C}$. -/
theorem alphaNatTransIso_hom_app {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M) (c : C) :
    (alphaNatTransIso hS hM).hom.app c = M.map (homOfLE (alphaVal_le hS c)) := rfl

/-- When $S \subseteq \mathcal{C}$ is finite and $\bot \in S$, an $R\mathcal{C}$-module $M$ is
$S$-determined if and only if $T_{\alpha}$ is an isomorphism. -/
theorem isSDetermined_iff_isIso_alphaNatTrans_of_bot_mem {S : Set C} (hS : S.Finite)
    (hbot : (⊥ : C) ∈ S) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ IsIso (alphaNatTrans hS M) :=
  (isSDetermined_iff_forall_inter_Iic_of_bot_mem hbot M).trans
    (forall_inter_Iic_iff_isIso_alphaNatTrans hS M)

/-- When $S \subseteq \mathcal{C}$ is finite and $\bot \in S$, an $R\mathcal{C}$-module $M$ is
$S$-determined if and only if $\alpha_S$ is an encoding of $M$. -/
theorem isSDetermined_iff_isEncodedBy_alphaFunctor_of_bot_mem {S : Set C} (hS : S.Finite)
    (hbot : (⊥ : C) ∈ S) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ IsEncodedBy (alphaFunctor S hS) M :=
  (isSDetermined_iff_forall_inter_Iic_of_bot_mem hbot M).trans
    (forall_inter_Iic_iff_isEncodedBy_alphaFunctor hS M)

end StronglyBoundedEncoding

/-! ### Specialization to subsets closed under `tildeSet` -/

section TildeClosedEncoding

variable {R : Type u} [CommRing R] {C : Type v} [SemilatticeSup C] [OrderBot C]

/-- When a finite subset $S \subseteq \mathcal{C}$ satisfies $\tilde{S} = S$, any poset functor
$f \colon \mathcal{C} \to S$ whose underlying map agrees with $\alpha_S(c)$ encodes an
$R\mathcal{C}$-module $M$ if and only if $M$ is $S$-determined. -/
theorem isSDetermined_iff_isEncodedBy_of_tildeSet_eq_self {S : Set C} (hS : S.Finite)
    (htilde : tildeSet S = S) (f : C ⥤ ↥S) (hf : ∀ c : C, (f.obj c).1 = alphaVal S hS c)
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ IsEncodedBy f M := by
  have hbot : (⊥ : C) ∈ S := htilde ▸ bot_mem_tildeSet
  rw [isSDetermined_iff_isEncodedBy_alphaFunctor_of_bot_mem hS hbot M]
  let eOrder : ↥(tildeSet S) ≃o ↥S := Set.orderIsoOfEq (tildeSet S) S htilde
  rw [← isEncodedBy_comp_orderIso_iff (alphaFunctor S hS) eOrder M]
  refine isEncodedBy_iff_of_natIso (NatIso.ofComponents (fun c ↦ eqToIso ?_)
    (fun _ ↦ Subsingleton.elim _ _)) M
  ext1
  change (eOrder ((alphaFunctor S hS).obj c)).1 = (f.obj c).1
  rw [hf c, alphaFunctor_obj]
  rfl

end TildeClosedEncoding

/-! ### Equivalence of finite presentation with pointwise finite presentation and $S$-determinacy -/

section FinitePresentationCharacterization

variable {R : Type u} [CommRing R]

section ForwardPoset

variable {P : Type v} [PartialOrder P]

private theorem isZero_biproduct_obj_of_forall_isZero {n : ℕ}
    (G : Fin n → (P ⥤ ModuleCat.{max v u} R)) (x : P)
    (hZero : ∀ i : Fin n, Limits.IsZero ((G i).obj x)) :
    Limits.IsZero ((⨁ G).obj x) := by
  let ev := (evaluation P (ModuleCat.{max v u} R)).obj x
  have hZeroBiprod : Limits.IsZero (⨁ ev.obj ∘ G) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ fun i ↦ (hZero i).eq_of_tgt _ _)
  exact hZeroBiprod.of_iso (ev.mapBiproduct G)

private theorem isIso_biproduct_map_of_forall_isIso {n : ℕ}
    (G : Fin n → (P ⥤ ModuleCat.{max v u} R)) {x y : P} (u : x ⟶ y)
    (hIso : ∀ i : Fin n, IsIso ((G i).map u)) :
    IsIso ((⨁ G).map u) := by
  let evX := (evaluation P (ModuleCat.{max v u} R)).obj x
  let evY := (evaluation P (ModuleCat.{max v u} R)).obj y
  let eX := evX.mapBiproduct G
  let eY := evY.mapBiproduct G
  let φ : (⨁ evX.obj ∘ G) ⟶ (⨁ evY.obj ∘ G) := biproduct.map fun i ↦ (G i).map u
  let ψ : (⨁ evY.obj ∘ G) ⟶ (⨁ evX.obj ∘ G) := biproduct.map fun i ↦ inv ((G i).map u)
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [φ, ψ, Category.assoc, biproduct.ι_map_assoc, biproduct.ι_map, Category.id_comp]
    by_cases hij : i = j
    · subst hij
      rw [IsIso.hom_inv_id_assoc]
    · rw [biproduct.ι_π_ne _ hij, comp_zero, comp_zero]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [φ, ψ, Category.assoc, biproduct.ι_map_assoc, biproduct.ι_map, Category.id_comp]
    by_cases hij : i = j
    · subst hij
      rw [IsIso.inv_hom_id_assoc]
    · rw [biproduct.ι_π_ne _ hij, comp_zero, comp_zero]
  have hconj : eX.inv ≫ (⨁ G).map u ≫ eY.hom = φ := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    have hι : biproduct.ι (evX.obj ∘ G) i ≫ eX.inv = (biproduct.ι G i).app x :=
      biproduct.ι_desc _ i
    have hπ : eY.hom ≫ biproduct.π (evY.obj ∘ G) j = (biproduct.π G j).app y :=
      biproduct.lift_π _ j
    rw [← Category.assoc, hι, Category.assoc, Category.assoc, hπ, biproduct.ι_map]
    rw [← Category.assoc, ← (biproduct.ι G i).naturality u, Category.assoc, ← NatTrans.comp_app]
    by_cases hij : i = j
    · subst hij
      rw [biproduct.ι_π_self, NatTrans.id_app, Category.comp_id, Category.assoc,
        biproduct.ι_π_self, Category.comp_id]
    · rw [biproduct.ι_π_ne _ hij, NatTrans.app_zero, comp_zero, Category.assoc,
        biproduct.ι_π_ne _ hij, comp_zero]
  have hMap : (⨁ G).map u = eX.hom ≫ φ ≫ eY.inv := by
    rw [← hconj]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have : IsIso φ := ⟨ψ, hφψ, hψφ⟩
  rw [hMap]
  infer_instance

/-- Over any poset $P$, every finitely presented $RP$-module $M$ is $S$-determined for some finite
subset $S \subseteq P$. -/
theorem IsFinitelyPresentedMod.exists_finite_isSDetermined
    {M : P ⥤ ModuleCat.{max v u} R} (hFP : IsFinitelyPresentedMod M) :
    ∃ S : Set P, S.Finite ∧ IsSDetermined S M := by
  obtain ⟨m, n, c, d, f, g, w, hex, hepi⟩ := (isFinitelyPresentedMod_iff_fin_biproduct M).mp hFP
  have : Epi g := hepi
  let S : Set P := Set.range c ∪ Set.range d
  refine ⟨S, (Set.finite_range c).union (Set.finite_range d),
    (isSDetermined_iff S M).mpr ⟨?_, ?_⟩⟩
  · intro x hx
    rw [mem_upset_iff]
    by_contra hxS
    push Not at hxS
    have hZeroF₀ : Limits.IsZero ((⨁ fun i : Fin n ↦ freeMorMod R (c i)).obj x) :=
      isZero_biproduct_obj_of_forall_isZero _ x fun i ↦
        isZero_freeMorMod_obj_of_not_le R (hxS (c i) (Or.inl ⟨i, rfl⟩))
    have hIdZero : 𝟙 (M.obj x) = 0 := by
      rw [← cancel_epi (g.app x)]
      exact hZeroF₀.eq_of_src _ _
    exact hx ((Limits.IsZero.iff_id_eq_zero (M.obj x)).mpr hIdZero)
  · intro x y hxy hEq
    let u : x ⟶ y := homOfLE hxy
    let F₁ := ⨁ fun j : Fin m ↦ freeMorMod R (d j)
    let F₀ := ⨁ fun i : Fin n ↦ freeMorMod R (c i)
    have hIso₁ : IsIso (F₁.map u) :=
      isIso_biproduct_map_of_forall_isIso _ u fun j ↦
        isIso_freeMorMod_map_of_le_iff R hxy <| by
          have hj := Set.ext_iff.mp hEq (d j)
          simpa [S, show d j ∈ S from Or.inr ⟨j, rfl⟩] using hj
    have hIso₀ : IsIso (F₀.map u) :=
      isIso_biproduct_map_of_forall_isIso _ u fun i ↦
        isIso_freeMorMod_map_of_le_iff R hxy <| by
          have hi := Set.ext_iff.mp hEq (c i)
          simpa [S, show c i ∈ S from Or.inl ⟨i, rfl⟩] using hi
    let evY := (evaluation P (ModuleCat.{max v u} R)).obj y
    have hexY : ((ShortComplex.mk f g w).map evY).Exact := hex.map evY
    have : Epi ((ShortComplex.mk f g w).map evY).g := by
      change Epi (g.app y)
      infer_instance
    have hk : f.app y ≫ (inv (F₀.map u) ≫ g.app x) = 0 := by
      have hnat : F₁.map u ≫ f.app y = f.app x ≫ F₀.map u := f.naturality u
      have hcomm : f.app y ≫ inv (F₀.map u) = inv (F₁.map u) ≫ f.app x := by
        rw [← cancel_epi (F₁.map u), ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
      rw [← Category.assoc, hcomm, Category.assoc, ← NatTrans.comp_app, w, NatTrans.app_zero,
        comp_zero]
    let invM : M.obj y ⟶ M.obj x := hexY.desc (inv (F₀.map u) ≫ g.app x) hk
    have hdesc : g.app y ≫ invM = inv (F₀.map u) ≫ g.app x := hexY.g_desc _ hk
    refine ⟨invM, ?_, ?_⟩
    · rw [← cancel_epi (g.app x), ← Category.assoc, ← g.naturality u, Category.assoc, hdesc,
        IsIso.hom_inv_id_assoc, Category.comp_id]
    · rw [← cancel_epi (g.app y), ← Category.assoc, hdesc, Category.assoc, ← g.naturality u,
        IsIso.inv_hom_id_assoc, Category.comp_id]

end ForwardPoset

section ConverseSemilattice

/-- Over any small category $\mathcal{C}$, if $M$ is $K$-generated for a finite set of objects
$K \subseteq \mathrm{Ob}(\mathcal{C})$ and $M(k)$ is a finitely generated $R$-module for every
$k \in K$, then $M$ admits an epimorphism from a finite biproduct of representable modules
$R[\mathrm{Mor}_{\mathcal{C}}(c_i, -)]$ with $c_i \in K$. -/
private theorem exists_fin_biproduct_epi_of_isSGenerated {D : Type v} [SmallCategory D]
    {K : Set D} (hK : K.Finite) {M : D ⥤ ModuleCat.{max v u} R}
    (hGen : IsSGenerated K M) (hFin : ∀ k ∈ K, Module.Finite R (M.obj k)) :
    ∃ (n : ℕ) (c : Fin n → D),
      (∀ i : Fin n, c i ∈ K) ∧
        ∃ (g : (⨁ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M), Epi g := by
  classical
  let fK : Finset D := hK.toFinset
  have hSpan : ∀ k : ↥fK, ∃ s : Finset (M.obj k.1), Submodule.span R (s : Set (M.obj k.1)) = ⊤ :=
    fun k ↦ by
      have := hFin k.1 (hK.mem_toFinset.mp k.2)
      exact Module.Finite.fg_top
  choose s hs using hSpan
  let I : Type := Σ a : Fin fK.card, Fin (s (fK.equivFin.symm a)).card
  obtain ⟨n, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  let c₀ : I → D := fun p ↦ (fK.equivFin.symm p.1).1
  let v₀ : (p : I) → M.obj (c₀ p) := fun p ↦ ((s (fK.equivFin.symm p.1)).equivFin.symm p.2).1
  let c : Fin n → D := fun i ↦ c₀ (eI.symm i)
  let v : (i : Fin n) → M.obj (c i) := fun i ↦ v₀ (eI.symm i)
  have hcMem : ∀ i : Fin n, c i ∈ K := fun i ↦
    hK.mem_toFinset.mp (fK.equivFin.symm (eI.symm i).1).2
  let g : (⨁ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M :=
    biproduct.desc fun i ↦ freeMorDesc (v i)
  refine ⟨n, c, hcMem, g, ?_⟩
  rw [NatTrans.epi_iff_epi_app]
  intro x
  rw [ModuleCat.epi_iff_surjective]
  let W : Submodule R (M.obj x) := LinearMap.range (g.app x).hom
  have hv_mem : ∀ (i : Fin n) (u : c i ⟶ x), M.map u (v i) ∈ W := by
    intro i u
    refine ⟨(biproduct.ι (fun i : Fin n ↦ freeMorMod R (c i)) i).app x
      (Finsupp.single u (1 : R)), ?_⟩
    change ((biproduct.ι (fun i : Fin n ↦ freeMorMod R (c i)) i ≫ g).app x)
      (Finsupp.single u (1 : R)) = M.map u (v i)
    rw [biproduct.ι_desc, freeMorDesc_app_single, one_smul]
  have hv₀_mem : ∀ (p : I) (u : c₀ p ⟶ x), M.map u (v₀ p) ∈ W := by
    intro p u
    have hi : ∀ (p' : I) (u' : c₀ p' ⟶ x), p' = eI.symm (eI p) → M.map u' (v₀ p') ∈ W := by
      rintro _ u' rfl
      exact hv_mem (eI p) u'
    exact hi p u (eI.symm_apply_apply p).symm
  have hs_mem : ∀ (a : Fin fK.card) (z : ↥(s (fK.equivFin.symm a)))
      (u : (fK.equivFin.symm a).1 ⟶ x), M.map u z.1 ∈ W := by
    intro a z u
    have hb : ∀ z' : ↥(s (fK.equivFin.symm a)),
        z' = (s (fK.equivFin.symm a)).equivFin.symm ((s (fK.equivFin.symm a)).equivFin z) →
        M.map u z'.1 ∈ W := by
      rintro _ rfl
      exact hv₀_mem ⟨a, (s (fK.equivFin.symm a)).equivFin z⟩ u
    exact hb z (Equiv.symm_apply_apply _ z).symm
  have ha_mem : ∀ (a : Fin fK.card) (m : M.obj (fK.equivFin.symm a).1)
      (u : (fK.equivFin.symm a).1 ⟶ x), M.map u m ∈ W := by
    intro a m u
    have hle : (⊤ : Submodule R (M.obj (fK.equivFin.symm a).1)) ≤ W.comap (M.map u).hom := by
      rw [← hs (fK.equivFin.symm a), Submodule.span_le]
      intro z hz
      exact hs_mem a ⟨z, hz⟩ u
    exact hle trivial
  have hk_mem : ∀ (k' : ↥fK) (m : M.obj k'.1) (u : k'.1 ⟶ x), M.map u m ∈ W := by
    intro k' m u
    have hk' : ∀ (k'' : ↥fK) (m' : M.obj k''.1) (u' : k''.1 ⟶ x),
        k'' = fK.equivFin.symm (fK.equivFin k') → M.map u' m' ∈ W := by
      rintro _ m' u' rfl
      exact ha_mem (fK.equivFin k') m' u'
    exact hk' k' m u (Equiv.symm_apply_apply _ k').symm
  have hMapMem : ∀ (s₀ : ObjectProperty.FullSubcategory (· ∈ K)) (u : s₀.obj ⟶ x)
      (m : M.obj s₀.obj), M.map u m ∈ W :=
    fun s₀ u m ↦ hk_mem ⟨s₀.obj, hK.mem_toFinset.mpr s₀.property⟩ m u
  let q : M.obj x ⟶ ModuleCat.of R (M.obj x ⧸ W) := ModuleCat.ofHom W.mkQ
  have hEpiRho : Epi (rhoMod K M) := (isSGenerated_iff K M).mp hGen
  let G : ObjectProperty.FullSubcategory (· ∈ K) → (D ⥤ ModuleCat.{max v u} R) :=
    fun s₀ ↦ tensorMorMod M s₀.obj
  let evX := (evaluation D (ModuleCat.{max v u} R)).obj x
  have hRhoQ : (rhoMod K M).app x ≫ q = 0 := by
    refine (isColimitOfPreserves evX (coproductIsCoproduct G)).hom_ext fun j ↦ ?_
    change (Sigma.ι G j.as).app x ≫ (rhoMod K M).app x ≫ q =
      (Sigma.ι G j.as).app x ≫ 0
    rw [comp_zero]
    refine ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext fun m ↦
      Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
    change W.mkQ ((rhoMod K M).app x ((Sigma.ι G j.as).app x (m ⊗ₜ[R] Finsupp.single u (1 : R)))) =
      0
    rw [rhoMod_ι_app_tmul_single, one_smul]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hMapMem j.as u m)
  have hqZero : q = 0 := (cancel_epi ((rhoMod K M).app x)).mp (by rw [comp_zero]; exact hRhoQ)
  intro y
  have hy0 : W.mkQ y = 0 := ConcreteCategory.congr_hom hqZero y
  exact (Submodule.Quotient.mk_eq_zero W).mp hy0

private theorem finite_biproduct_freeMorMod_obj {P : Type v} [PartialOrder P]
    {n : ℕ} (c : Fin n → P) (x : P) :
    Module.Finite R ((⨁ fun i : Fin n ↦ freeMorMod R (c i)).obj x) := by
  have : Module.FinitePresentation R ((⨁ fun i : Fin n ↦ freeMorMod R (c i)).obj x) :=
    Module.FinitePresentation.of_equiv
      (((evaluation P (ModuleCat.{max v u} R)).obj x).mapBiproduct
        (fun i : Fin n ↦ freeMorMod R (c i)) ≪≫
        ModuleCat.biproductIsoPi (fun i : Fin n ↦ (freeMorMod R (c i)).obj x)).symm.toLinearEquiv
  infer_instance

variable {C : Type v} [SemilatticeSup C] [OrderBot C]

/-- Over a join-semilattice with bottom $\mathcal{C}$, if an $R\mathcal{C}$-module $M$ is
$S$-determined for a finite subset $S \subseteq \mathcal{C}$ and $M(c)$ is a finitely generated
$R$-module for every $c \in \hat{S}$, then $M$ is finitely generated as an $R\mathcal{C}$-module. -/
theorem isFinitelyGeneratedMod_of_isSDetermined_of_finite_hatSet {S : Set C} (hS : S.Finite)
    {M : C ⥤ ModuleCat.{max v u} R} (hM : IsSDetermined S M)
    (hFin : ∀ k ∈ hatSet S, Module.Finite R (M.obj k)) :
    IsFinitelyGeneratedMod M := by
  have hPres : IsSPresented (hatSet S) M := isSPresented_hatSet_of_isSDetermined hS hM
  obtain ⟨n, c, _, g, hg⟩ :=
    exists_fin_biproduct_epi_of_isSGenerated (hatSet_finite hS)
      ((isSPresented_iff (hatSet S) M).mp hPres).1 hFin
  exact (isFinitelyGeneratedMod_iff_fin_biproduct M).mpr ⟨n, c, g, hg⟩

/-- Over a join-semilattice with bottom $\mathcal{C}$, if an $R\mathcal{C}$-module $M$ is pointwise
finitely presented and $S$-determined for a finite subset $S \subseteq \mathcal{C}$, then $M$ is
finitely presented as an $R\mathcal{C}$-module. -/
theorem isFinitelyPresentedMod_of_isPointwiseFP_of_isSDetermined
    {M : C ⥤ ModuleCat.{max v u} R} (hFP : IsPointwiseFinitelyPresented M)
    {S : Set C} (hS : S.Finite) (hM : IsSDetermined S M) :
    IsFinitelyPresentedMod M := by
  let K : Set C := hatSet S
  have hK : K.Finite := hatSet_finite hS
  have hPres : IsSPresented K M := isSPresented_hatSet_of_isSDetermined hS hM
  have hFinM : ∀ k ∈ K, Module.Finite R (M.obj k) := fun k _ ↦ by
    have := (isPointwiseFinitelyPresented_iff M).mp hFP k
    infer_instance
  obtain ⟨n, c, hcMem, g, hg⟩ :=
    exists_fin_biproduct_epi_of_isSGenerated hK ((isSPresented_iff K M).mp hPres).1 hFinM
  let F₀ : C ⥤ ModuleCat.{max v u} R := ⨁ fun i : Fin n ↦ freeMorMod R (c i)
  let L : C ⥤ ModuleCat.{max v u} R := kernel g
  have hGenF₀ : IsSGenerated K F₀ :=
    isSGenerated_biproduct _ fun i ↦ isSGenerated_freeMorMod_of_mem (hcMem i)
  have hShort : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact g
      mono_f := inferInstance
      epi_g := hg }
  have hGenL : IsSGenerated K L :=
    ((isSPresented_iff K M).mp hPres).2 (kernel.ι g) g (kernel.condition g) hShort hGenF₀
  have hFinL : ∀ k ∈ K, Module.Finite R (L.obj k) := fun k _ ↦ by
    have : Module.Finite R (F₀.obj k) := finite_biproduct_freeMorMod_obj c k
    have : Module.FinitePresentation R (M.obj k) :=
      (isPointwiseFinitelyPresented_iff M).mp hFP k
    have hsurj : Function.Surjective (g.app k).hom :=
      (ModuleCat.epi_iff_surjective (g.app k)).mp inferInstance
    have hinj : Function.Injective ((kernel.ι g).app k).hom :=
      (ModuleCat.mono_iff_injective ((kernel.ι g).app k)).mp inferInstance
    have hfg_ker : (LinearMap.ker (g.app k).hom).FG :=
      Module.FinitePresentation.fg_ker (g.app k).hom hsurj
    have hrange : LinearMap.range ((kernel.ι g).app k).hom = LinearMap.ker (g.app k).hom :=
      ShortComplex.Exact.moduleCat_range_eq_ker
        ((ShortComplex.kernelSequence_exact g).map ((evaluation C (ModuleCat.{max v u} R)).obj k))
    have : Module.Finite R (LinearMap.range ((kernel.ι g).app k).hom) :=
      Module.Finite.iff_fg.mpr (hrange ▸ hfg_ker)
    exact Module.Finite.equiv (LinearEquiv.ofInjective ((kernel.ι g).app k).hom hinj).symm
  obtain ⟨m, d, _, h, hh⟩ := exists_fin_biproduct_epi_of_isSGenerated hK hGenL hFinL
  let f : (⨁ fun j : Fin m ↦ freeMorMod R (d j)) ⟶ F₀ := h ≫ kernel.ι g
  have w : f ≫ g = 0 := by
    change (h ≫ kernel.ι g) ≫ g = 0
    rw [Category.assoc, kernel.condition, comp_zero]
  have : Epi g := hg
  have : Epi h := hh
  let hexK : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).Exact :=
    ShortComplex.kernelSequence_exact g
  have : Epi (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).g := hg
  have hk_ker : ∀ {Z : C ⥤ ModuleCat.{max v u} R} (k : F₀ ⟶ Z),
      f ≫ k = 0 → kernel.ι g ≫ k = 0 := fun k hk ↦ by
    apply (cancel_epi h).mp
    rw [comp_zero, ← Category.assoc]
    exact hk
  rw [isFinitelyPresentedMod_iff_fin_biproduct_isColimit]
  refine ⟨m, n, c, d, f, g, w, ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun k hk ↦ hexK.desc k (hk_ker k hk))
    (fun k hk ↦ hexK.g_desc k (hk_ker k hk))
    (fun k hk u hu ↦ (cancel_epi g).mp (hu.trans (hexK.g_desc k (hk_ker k hk)).symm))⟩⟩

/-- Over any join-semilattice with bottom $\mathcal{C}$ and commutative ring $R$, an
$R\mathcal{C}$-module $M$ is finitely presented if and only if $M$ is pointwise finitely presented
and $S$-determined for some finite subset $S \subseteq \mathcal{C}$. -/
theorem isFinitelyPresentedMod_iff_isPointwiseFP_and_exists_isSDetermined
    (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyPresentedMod M ↔
      IsPointwiseFinitelyPresented M ∧ ∃ S : Set C, S.Finite ∧ IsSDetermined S M :=
  ⟨fun h ↦ ⟨h.isPointwiseFinitelyPresented, h.exists_finite_isSDetermined⟩,
    fun ⟨hFP, _, hS, hM⟩ ↦ isFinitelyPresentedMod_of_isPointwiseFP_of_isSDetermined hFP hS hM⟩

end ConverseSemilattice

end FinitePresentationCharacterization

end Papers.arxiv_2301_08538
