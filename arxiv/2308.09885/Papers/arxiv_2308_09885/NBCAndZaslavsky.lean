module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.WhitneyInvariants

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Independence, Broken Circuits, and the Affine NBC Theorem

Formalization of affine independence, affine rank, affine circuits, affine broken circuits,
affine NBC sets, and the Affine NBC Theorem (Section 4.1, Theorem 4.1 `\label{affine-NBC}` and
Equation `\eqref{NBC-Theorem}`) from `Extension-Affine.tex`
(`arXiv:2308.09885`).

## Main declarations

- **Affine independence, circuits, broken circuits & Affine NBC sets**:
  `IsAffinelyIndep`, `isAffinelyIndep_def`, `affSubsetRank`, `IsAffineBasisOf`,
  `IsAffineCircuit`, `IsAffineBrokenCircuit`, `affineNBCSet`, `affineNBCSet_def`.
- **Affine NBC Theorem**:
  `isAffinelyIndep_iff_linearIndependent`, `isAffinelyIndep_of_mem_affineNBCSet`,
  `card_affineNBCSet_eq_add_restrict`, `affine_nbc_theorem`,
  `whitneyCoeff_eq_sum_card_affineNBCSet`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, Section 4.1
lines 574–590). Errata: none in this section.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### Affine independence, circuits, broken circuits, and the Affine NBC Theorem -/

section AffineNBC

variable {F V ι ι' : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A subset `S : Finset ι` of hyperplanes in `A` is affinely independent if `⋂_{i ∈ S} H_i ≠ ∅`
and `dim V - dim(⋂_{i ∈ S} H_i) = #S` (Section 4.1). -/
def IsAffinelyIndep (A : ι → (V →ₗ[F] F) × F) (S : Finset ι) : Prop :=
  (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ∧
    finrank F V - finrank F (vectorSpan F (⋂ i ∈ S, affineHyperplaneSet (A i))) = S.card

lemma isAffinelyIndep_def (A : ι → (V →ₗ[F] F) × F) (S : Finset ι) :
    IsAffinelyIndep A S ↔
      (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ∧
        finrank F V - finrank F (vectorSpan F (⋂ i ∈ S, affineHyperplaneSet (A i))) = S.card :=
  Iff.rfl

/-- Affine rank `rank_A(J) = max {#I | I ⊆ J, I affinely independent}` (Section 4.1). -/
noncomputable def affSubsetRank (A : ι → (V →ₗ[F] F) × F) (J : Finset ι) : ℕ := by
  classical
  exact (J.powerset.filter fun I ↦ IsAffinelyIndep A I).sup Finset.card

lemma affSubsetRank_def (A : ι → (V →ₗ[F] F) × F)
    [DecidablePred fun I ↦ IsAffinelyIndep A I] (J : Finset ι) :
    affSubsetRank A J = (J.powerset.filter fun I ↦ IsAffinelyIndep A I).sup Finset.card := by
  classical
  unfold affSubsetRank; convert rfl

/-- `I` is an affine basis of `J` if `I ⊆ J`, `I` is affinely independent, and
`#I = rank_A(J)`. -/
def IsAffineBasisOf (A : ι → (V →ₗ[F] F) × F) (I J : Finset ι) : Prop :=
  I ⊆ J ∧ IsAffinelyIndep A I ∧ I.card = affSubsetRank A J

lemma isAffineBasisOf_def (A : ι → (V →ₗ[F] F) × F) (I J : Finset ι) :
    IsAffineBasisOf A I J ↔ I ⊆ J ∧ IsAffinelyIndep A I ∧ I.card = affSubsetRank A J :=
  Iff.rfl

/-- `I` is an affine circuit of `A` if `⋂_{i ∈ I} H_i ≠ ∅`, `I` is affinely dependent, and every
proper subset of `I` is affinely independent (Section 4.1). -/
def IsAffineCircuit (A : ι → (V →ₗ[F] F) × F) (I : Finset ι) : Prop :=
  (⋂ i ∈ I, affineHyperplaneSet (A i)).Nonempty ∧
    ¬ IsAffinelyIndep A I ∧ ∀ J ⊂ I, IsAffinelyIndep A J

lemma isAffineCircuit_def (A : ι → (V →ₗ[F] F) × F) (I : Finset ι) :
    IsAffineCircuit A I ↔
      (⋂ i ∈ I, affineHyperplaneSet (A i)).Nonempty ∧
        ¬ IsAffinelyIndep A I ∧ ∀ J ⊂ I, IsAffinelyIndep A J :=
  Iff.rfl

/-- `B` is an affine broken circuit of `A` w.r.t. `ord` if `B = I \ {min_ord(I)}` for some
nonempty affine circuit `I` (Section 4.1). -/
def IsAffineBrokenCircuit (A : ι → (V →ₗ[F] F) × F) (ord : LinearOrder ι) (B : Finset ι) : Prop :=
  ∃ (I : Finset ι) (hI : I.Nonempty),
    IsAffineCircuit A I ∧ B = @Finset.erase _ ord.toDecidableEq I (@Finset.min' _ ord I hI)

lemma isAffineBrokenCircuit_def (A : ι → (V →ₗ[F] F) × F) (ord : LinearOrder ι) (B : Finset ι) :
    IsAffineBrokenCircuit A ord B ↔
      ∃ (I : Finset ι) (hI : I.Nonempty),
        IsAffineCircuit A I ∧ B = @Finset.erase _ ord.toDecidableEq I (@Finset.min' _ ord I hI) :=
  Iff.rfl

/-- Collection `NBC_k(A)` of affine NBC `k`-subsets of `ι` w.r.t. `ord` (Section 4.1): `k`-subsets
with nonempty hyperplane intersection containing no affine broken circuit. -/
noncomputable def affineNBCSet [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (ord : LinearOrder ι)
    (k : ℕ) : Finset (Finset ι) := by
  classical
  exact (Finset.univ : Finset (Finset ι)).filter fun S ↦
    S.card = k ∧ (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ∧
      ∀ B, IsAffineBrokenCircuit A ord B → ¬ B ⊆ S

lemma affineNBCSet_def [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (ord : LinearOrder ι)
    (k : ℕ) :
    affineNBCSet A ord k = by
      classical
      exact (Finset.univ : Finset (Finset ι)).filter fun S ↦
        S.card = k ∧ (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ∧
          ∀ B, IsAffineBrokenCircuit A ord B → ¬ B ⊆ S := by
  dsimp only [affineNBCSet]

private lemma iInf_ker_le_ker_iff_mem_span {ι : Type*} (f : ι → (V →ₗ[F] F)) (g : V →ₗ[F] F)
    (s : Finset ι) :
    (⨅ i ∈ s, LinearMap.ker (f i)) ≤ LinearMap.ker g ↔
      g ∈ Submodule.span F (f '' (s : Set ι)) := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, Submodule.mem_sup]
    have hinf : (⨅ i ∈ insert a s, LinearMap.ker (f i)) =
        LinearMap.ker (f a) ⊓ (⨅ i ∈ s, LinearMap.ker (f i)) := by
      ext x; simp
    rw [hinf]
    let K := ⨅ i ∈ s, LinearMap.ker (f i)
    constructor
    · intro hle
      by_cases hK : K ≤ LinearMap.ker g
      · exact ⟨0, Submodule.zero_mem _, g, (ih g).mp hK, zero_add g⟩
      · obtain ⟨v, hvK, hgv⟩ : ∃ v ∈ K, g v ≠ 0 := by
          by_contra h; push Not at h; exact hK fun x hx ↦ LinearMap.mem_ker.mpr (h x hx)
        have hfav : f a v ≠ 0 := fun h0 ↦ hgv (LinearMap.mem_ker.mp
          (hle (Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr h0, hvK⟩)))
        let c : F := g v / f a v
        have hK' : K ≤ LinearMap.ker (g - c • f a) := by
          intro x hxK
          let w : V := x - (f a x / f a v) • v
          have hwK : w ∈ K := K.sub_mem hxK (K.smul_mem _ hvK)
          have hwfa : w ∈ LinearMap.ker (f a) := by
            rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfav, sub_self]
          have hwg : g w = 0 := LinearMap.mem_ker.mp (hle (Submodule.mem_inf.mpr ⟨hwfa, hwK⟩))
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hwg
          rw [hwg]; dsimp only [c]; ring
        have hy := (ih (g - c • f a)).mp hK'
        exact ⟨c • f a, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
          g - c • f a, hy, add_sub_cancel _ _⟩
    · rintro ⟨z, hz, y, hy, rfl⟩ x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rcases Submodule.mem_inf.mp hx with ⟨hfa, hxK⟩
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.mem_ker.mp hfa, mul_zero, zero_add]
      exact LinearMap.mem_ker.mp ((ih y).mpr hy hxK)

private lemma finrank_ker_inf_eq_pred_of_not_le [Module.Finite F V]
    (h : V →ₗ[F] F) (K : Submodule F V) (hnot : ¬ K ≤ LinearMap.ker h) :
    finrank F ↥(LinearMap.ker h ⊓ K) + 1 = finrank F K := by
  obtain ⟨v, hvK, hhv⟩ : ∃ v ∈ K, h v ≠ 0 := by
    by_contra h0; push Not at h0; exact hnot fun x hx ↦ LinearMap.mem_ker.mpr (h0 x hx)
  let g : K →ₗ[F] F := h.comp K.subtype
  have htop : LinearMap.range g = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / h v) • ⟨v, hvK⟩, by
      simp only [g, LinearMap.comp_apply, map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hhv⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [htop, finrank_top, Module.finrank_self] at hrn
  have hmap : (LinearMap.ker g).map K.subtype = LinearMap.ker h ⊓ K := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, g, LinearMap.comp_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy, y.2⟩, fun ⟨hfx, hxK⟩ ↦ ⟨⟨x, hxK⟩, hfx, rfl⟩⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective K.subtype (Submodule.injective_subtype K) (LinearMap.ker g)).symm
  rw [hmap] at hfin; omega

private lemma finrank_sub_iInf_ker_eq_card_iff [Module.Finite F V]
    (f : ι → (V →ₗ[F] F)) (s : Finset ι) :
    finrank F V - finrank F ↥(⨅ i ∈ s, LinearMap.ker (f i)) = s.card ↔
      LinearIndependent F (fun i : s ↦ f i.1) := by
  classical
  have hempty_top : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (f i)) = ⊤ := by ext x; simp
  induction s using Finset.induction_on with
  | empty => rw [hempty_top, finrank_top, Nat.sub_self, Finset.card_empty]; simp
  | insert a s ha ih =>
    have hinf : (⨅ i ∈ insert a s, LinearMap.ker (f i)) =
        LinearMap.ker (f a) ⊓ (⨅ i ∈ s, LinearMap.ker (f i)) := by ext x; simp
    have hK_le : ∀ t : Finset ι,
        finrank F V - finrank F ↥(⨅ i ∈ t, LinearMap.ker (f i)) ≤ t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => rw [hempty_top, finrank_top, Nat.sub_self, Finset.card_empty]
      | insert b s' hb ih' =>
        have hinf' : (⨅ i ∈ insert b s', LinearMap.ker (f i)) =
            LinearMap.ker (f b) ⊓ (⨅ i ∈ s', LinearMap.ker (f i)) := by ext x; simp
        by_cases hsub : (⨅ i ∈ s', LinearMap.ker (f i)) ≤ LinearMap.ker (f b)
        · have heq : LinearMap.ker (f b) ⊓ (⨅ i ∈ s', LinearMap.ker (f i)) =
              ⨅ i ∈ s', LinearMap.ker (f i) := inf_of_le_right hsub
          rw [hinf', heq, Finset.card_insert_of_notMem hb]
          exact ih'.trans (Nat.le_succ _)
        · have hpred := finrank_ker_inf_eq_pred_of_not_le (f b) _ hsub
          have hKV : finrank F ↥(⨅ i ∈ s', LinearMap.ker (f i)) ≤ finrank F V :=
            Submodule.finrank_le _
          rw [hinf', Finset.card_insert_of_notMem hb]; omega
    have hs_le := hK_le s
    have hli_iff : LinearIndependent F (fun i : (insert a s : Finset ι) ↦ f i.1) ↔
        LinearIndependent F (fun i : s ↦ f i.1) ∧ f a ∉ Submodule.span F (f '' (s : Set ι)) := by
      have himg : Submodule.span F (Set.range fun i : s ↦ f i.1) =
          Submodule.span F (f '' (s : Set ι)) := by congr 1; ext y; simp
      rw [← himg]
      let e : Option s ≃ (insert a s : Finset ι) :=
        { toFun := fun o ↦ o.elim ⟨a, Finset.mem_insert_self a s⟩
            fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩
          invFun := fun i ↦ if h : i.1 = a then none else
            some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some i =>
              have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
              simp [hne]
          right_inv := fun i ↦ by
            by_cases h : i.1 = a
            · simp only [h, ↓reduceDIte, Option.elim_none]
              exact Subtype.ext (h.symm : a = i.1)
            · simp [h] }
      rw [← linearIndependent_equiv e]
      have hopt : ((fun i : (insert a s : Finset ι) ↦ f i.1) ∘ e) =
          Option.elim' (f a) (fun i : s ↦ f i.1) := by
        funext o; cases o <;> rfl
      rw [hopt, linearIndependent_option]
      exact Iff.rfl
    have ih_symm : LinearIndependent F (fun i : s ↦ f i.1) ↔
        finrank F V - finrank F ↥(⨅ i ∈ s, LinearMap.ker (f i)) = s.card := ih.symm
    rw [hinf, Finset.card_insert_of_notMem ha, hli_iff, ih_symm, ← iInf_ker_le_ker_iff_mem_span]
    by_cases hsub : (⨅ i ∈ s, LinearMap.ker (f i)) ≤ LinearMap.ker (f a)
    · rw [inf_of_le_right hsub]
      exact ⟨fun h ↦ by omega, fun ⟨_, hnot⟩ ↦ absurd hsub hnot⟩
    · have hpred := finrank_ker_inf_eq_pred_of_not_le (f a) _ hsub
      have hKV : finrank F ↥(⨅ i ∈ s, LinearMap.ker (f i)) ≤ finrank F V := Submodule.finrank_le _
      exact ⟨fun h ↦ ⟨by omega, hsub⟩, fun ⟨h, _⟩ ↦ by omega⟩

/-- Characterization of affine independence of `S` as nonemptiness of `⋂_{i ∈ S} H_i` together
with linear independence of the normal linear functionals `(A i).1` for `i ∈ S`. -/
theorem isAffinelyIndep_iff_linearIndependent [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) (S : Finset ι) :
    IsAffinelyIndep A S ↔
      (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ∧
        LinearIndependent F (fun i : S ↦ (A i.1).1) := by
  refine and_congr_right fun hne ↦ ?_
  rw [vectorSpan_affineFlat_eq_iInf_ker hne rfl]
  exact finrank_sub_iInf_ker_eq_card_iff (fun i ↦ (A i).1) S

private lemma isAffinelyIndep_empty [Module.Finite F V] (A : ι → (V →ₗ[F] F) × F) :
    IsAffinelyIndep A ∅ := by
  rw [isAffinelyIndep_iff_linearIndependent]
  exact ⟨⟨0, by simp⟩, linearIndependent_empty_type⟩

private lemma isAffinelyIndep_subset [Module.Finite F V] {A : ι → (V →ₗ[F] F) × F}
    {S T : Finset ι} (hS : IsAffinelyIndep A S) (hTS : T ⊆ S) :
    IsAffinelyIndep A T := by
  rw [isAffinelyIndep_iff_linearIndependent] at hS ⊢
  refine ⟨hS.1.mono (Set.biInter_subset_biInter_left hTS), ?_⟩
  exact hS.2.comp (fun i : T ↦ ⟨i.1, hTS i.2⟩) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma exists_circuit_subset_of_not_isAffinelyIndep {A : ι → (V →ₗ[F] F) × F}
    {S : Finset ι} (hne : (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty)
    (hnot : ¬ IsAffinelyIndep A S) :
    ∃ I ⊆ S, IsAffineCircuit A I := by
  classical
  let C := S.powerset.filter fun I ↦ ¬ IsAffinelyIndep A I
  have hSC : S ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hnot⟩
  obtain ⟨I, hIC, hmin⟩ := C.exists_min_image Finset.card ⟨S, hSC⟩
  obtain ⟨hIS, hInot⟩ := Finset.mem_filter.mp hIC
  rw [Finset.mem_powerset] at hIS
  refine ⟨I, hIS, hne.mono (Set.biInter_subset_biInter_left hIS), hInot, fun J hJI ↦ ?_⟩
  by_contra hJnot
  have hJC : J ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hJI.le.trans hIS), hJnot⟩
  exact not_lt_of_ge (hmin J hJC) (Finset.card_lt_card hJI)

/-- Every affine NBC set is affinely independent (Section 4.1). -/
theorem isAffinelyIndep_of_mem_affineNBCSet [Fintype ι] [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} {ord : LinearOrder ι} {k : ℕ} {S : Finset ι}
    (hS : S ∈ affineNBCSet A ord k) : IsAffinelyIndep A S := by
  classical
  obtain ⟨_, hne, hnbc⟩ := (Finset.mem_filter.mp hS).2
  by_contra hnot
  obtain ⟨I, hIS, hIcirc⟩ := exists_circuit_subset_of_not_isAffinelyIndep hne hnot
  have hIne : I.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact hIcirc.2.1 (isAffinelyIndep_empty A)
  refine hnbc (@Finset.erase _ ord.toDecidableEq I (@Finset.min' _ ord I hIne))
    ⟨I, hIne, hIcirc, rfl⟩ ?_
  exact (@Finset.erase_subset _ ord.toDecidableEq _ I).trans hIS

private lemma preimage_map_orderIso_eq {α β : Type*} (e : α ≃ β) (S : Finset β) :
    (S.preimage e e.injective.injOn).map e.toEmbedding = S := by
  classical
  ext x; simp only [Finset.mem_map, Finset.mem_preimage, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩

private lemma card_affineNBCSet_congr_orderIso [Fintype ι] [Fintype ι']
    {B : ι' → (V →ₗ[F] F) × F} {A : ι → (V →ₗ[F] F) × F}
    {ord' : LinearOrder ι'} {ord : LinearOrder ι}
    (e : @OrderIso ι' ι ord'.toLE ord.toLE)
    (hAB : ∀ j : ι', B j = A (e j)) (k : ℕ) :
    (affineNBCSet B ord' k).card = (affineNBCSet A ord k).card := by
  classical
  have hinter_eq : ∀ S' : Finset ι', (⋂ j ∈ S', affineHyperplaneSet (B j)) =
      (⋂ i ∈ S'.map e.toEquiv.toEmbedding, affineHyperplaneSet (A i)) := fun S' ↦ by
    ext x; simp only [Set.mem_iInter, Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
    exact ⟨fun h i ⟨j, hj, hji⟩ ↦ hji ▸ hAB j ▸ h j hj, fun h j hj ↦ hAB j ▸ h (e j) ⟨j, hj, rfl⟩⟩
  have hind : ∀ S' : Finset ι',
      IsAffinelyIndep B S' ↔ IsAffinelyIndep A (S'.map e.toEquiv.toEmbedding) := fun S' ↦ by
    rw [isAffinelyIndep_def, isAffinelyIndep_def, hinter_eq S', Finset.card_map]
  have hcirc : ∀ I' : Finset ι',
      IsAffineCircuit B I' ↔ IsAffineCircuit A (I'.map e.toEquiv.toEmbedding) := fun I' ↦ by
    refine and_congr (by rw [hinter_eq I']) (and_congr (not_congr (hind I'))
      ⟨fun h J hJ ↦ ?_, fun h J' hJ' ↦ ?_⟩)
    · have hJeq := preimage_map_orderIso_eq e.toEquiv J
      rw [← hJeq] at hJ ⊢
      exact (hind _).mp (h _ (Finset.map_ssubset_map.mp hJ))
    · exact (hind J').mpr (h _ (Finset.map_ssubset_map.mpr hJ'))
  have hmin_map : ∀ (I' : Finset ι') (hI' : I'.Nonempty),
      @Finset.min' _ ord (I'.map e.toEquiv.toEmbedding) hI'.map =
        e (@Finset.min' _ ord' I' hI') := fun I' hI' ↦ le_antisymm
    (@Finset.min'_le _ ord _ _ (Finset.mem_map_of_mem _ (@Finset.min'_mem _ ord' I' hI')))
    ((@Finset.le_min'_iff _ ord _ _).mpr fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact e.map_rel_iff.mpr (@Finset.min'_le _ ord' I' y hy))
  have hbc : ∀ B₀ : Finset ι',
      IsAffineBrokenCircuit B ord' B₀ ↔
        IsAffineBrokenCircuit A ord (B₀.map e.toEquiv.toEmbedding) := fun B₀ ↦ by
    constructor
    · rintro ⟨I', hI', hIc, rfl⟩
      refine ⟨I'.map e.toEquiv.toEmbedding, hI'.map, (hcirc I').mp hIc, ?_⟩
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv,
        @Finset.mem_erase _ ord.toDecidableEq, @Finset.mem_erase _ ord'.toDecidableEq]
      rw [hmin_map I' hI']
      exact ⟨fun ⟨y, ⟨hne, hy⟩, hyx⟩ ↦ ⟨fun h ↦ hne (e.injective (hyx.trans h)), ⟨y, hy, hyx⟩⟩,
        fun ⟨hne, y, hy, hyx⟩ ↦ ⟨y, ⟨fun h ↦ hne (hyx ▸ congrArg e h), hy⟩, hyx⟩⟩
    · rintro ⟨I, hI, hIc, hBeq⟩
      let I' := I.preimage e.toEquiv e.injective.injOn
      have hIeq := preimage_map_orderIso_eq e.toEquiv I
      have hI'ne : I'.Nonempty := by
        obtain ⟨x, hx⟩ := hI; exact ⟨e.symm x, Finset.mem_preimage.mpr (by simpa using hx)⟩
      refine ⟨I', hI'ne, (hcirc I').mpr (hIeq.symm ▸ hIc), ?_⟩
      ext y
      have hmem : e y ∈ B₀.map e.toEquiv.toEmbedding ↔
          e y ∈ @Finset.erase _ ord.toDecidableEq I (@Finset.min' _ ord I hI) := by rw [hBeq]
      have hmin' : @Finset.min' _ ord I hI = e (@Finset.min' _ ord' I' hI'ne) := by
        rw [← hmin_map I' hI'ne]
        exact le_antisymm
          (@Finset.min'_le _ ord I _ (hIeq ▸ @Finset.min'_mem _ ord _ hI'ne.map))
          (@Finset.min'_le _ ord _ _ (hIeq.symm ▸ @Finset.min'_mem _ ord I hI))
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv,
        e.injective.eq_iff, exists_eq_right, @Finset.mem_erase _ ord.toDecidableEq,
        hmin'] at hmem
      rw [e.injective.ne_iff] at hmem
      exact hmem.trans ⟨fun ⟨hne, hyI⟩ ↦ (@Finset.mem_erase _ ord'.toDecidableEq _ _ _).mpr
          ⟨hne, Finset.mem_preimage.mpr hyI⟩,
        fun hy ↦ let ⟨hne, hyI'⟩ := (@Finset.mem_erase _ ord'.toDecidableEq _ _ _).mp hy
          ⟨hne, Finset.mem_preimage.mp hyI'⟩⟩
  refine Finset.card_bij (fun S' _ ↦ S'.map e.toEquiv.toEmbedding)
    (fun S' hS' ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun S hS ↦ ?_)
  · simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
    obtain ⟨hcard, hne, hnbc⟩ := hS'
    refine ⟨by simp [hcard], by rwa [← hinter_eq S'], fun B hB hBS ↦ ?_⟩
    have hBeq := preimage_map_orderIso_eq e.toEquiv B
    refine hnbc _ ((hbc _).mpr (hBeq.symm ▸ hB)) fun y hy ↦ ?_
    have hmem : e y ∈ S'.map e.toEquiv.toEmbedding := hBS (hBeq ▸ Finset.mem_map_of_mem _ hy)
    simpa using hmem
  · simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨hcard, hne, hnbc⟩ := hS
    have hSeq := preimage_map_orderIso_eq e.toEquiv S
    refine ⟨S.preimage e.toEquiv e.injective.injOn, ⟨?_, by rwa [hinter_eq _, hSeq],
      fun B' hB' hB'S' ↦ ?_⟩, hSeq⟩
    · rw [← hSeq, Finset.card_map] at hcard; exact hcard
    · exact hnbc _ ((hbc B').mp hB') (hSeq ▸ Finset.map_subset_map.mpr hB'S')

private lemma isAffinelyIndep_insert_last_iff [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (h_lin : (A (Fin.last m)).1 ≠ 0)
    (T' : Finset {j : Fin (m + 1) // ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆
      affineHyperplaneSet (A j)}) :
    IsAffinelyIndep (arrRestrict A (flatOfHyperplane A (Fin.last m) h_lin)) T' ↔
      IsAffinelyIndep A (insert (Fin.last m) (T'.image Subtype.val)) := by
  classical
  let Hfl := flatOfHyperplane A (Fin.last m) h_lin
  have hdim : finrank F (dirSubspace Hfl) + 1 = finrank F V :=
    finrank_dirSubspace_flatOfHyperplane A (Fin.last m) h_lin
  have hinter_iff :
      (⋂ k ∈ T', affineHyperplaneSet (arrRestrict A Hfl k)).Nonempty ↔
        (⋂ j ∈ insert (Fin.last m) (T'.image Subtype.val), affineHyperplaneSet (A j)).Nonempty := by
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨basePoint Hfl + v.1, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact (mem_affineFlat_set_iff_add_dirSubspace Hfl).mpr ⟨v, rfl⟩
      · obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hjT
        exact mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv k hkT)
    · rintro ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Hfl).mp
        (Set.mem_iInter₂.mp hx (Fin.last m) (Finset.mem_insert_self _ _))
      refine ⟨v, Set.mem_iInter₂.mpr fun k hkT ↦ ?_⟩
      rw [mem_affineHyperplaneSet_arrRestrict]
      exact Set.mem_iInter₂.mp hx k.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkT))
  have hcard : (insert (Fin.last m) (T'.image Subtype.val)).card = T'.card + 1 := by
    have hnot : Fin.last m ∉ T'.image Subtype.val := by
      rw [Finset.mem_image]; rintro ⟨k, _, hk⟩; exact k.2 (by rw [hk, set_flatOfHyperplane])
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Subtype.val_injective]
  refine and_congr hinter_iff ?_
  have himg_eq :
      (fun v : ↥(dirSubspace Hfl) ↦ basePoint Hfl + v.1) ''
          (⋂ k ∈ T', affineHyperplaneSet (arrRestrict A Hfl k)) =
        ⋂ j ∈ insert (Fin.last m) (T'.image Subtype.val), affineHyperplaneSet (A j) := by
    ext x; simp only [Set.mem_image, Set.mem_iInter, mem_affineHyperplaneSet_arrRestrict,
      Finset.mem_insert, Finset.mem_image]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨v, hv, rfl⟩ j (rfl | ⟨k, hkT, rfl⟩)
      · exact (mem_affineFlat_set_iff_add_dirSubspace Hfl).mpr ⟨v, rfl⟩
      · exact hv k hkT
    · obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Hfl).mp
        (hx (Fin.last m) (Or.inl rfl))
      exact ⟨v, fun k hkT ↦ hx k.1 (Or.inr ⟨k, hkT, rfl⟩), rfl⟩
  have hmap : (vectorSpan F (⋂ k ∈ T', affineHyperplaneSet (arrRestrict A Hfl k))).map
      (dirSubspace Hfl).subtype =
      vectorSpan F
        (⋂ j ∈ insert (Fin.last m) (T'.image Subtype.val), affineHyperplaneSet (A j)) := by
    rw [← himg_eq]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change u.1 - v.1 ∈ vectorSpan F _
      rw [show u.1 - v.1 = (basePoint Hfl + u.1) - (basePoint Hfl + v.1) by abel]
      exact vsub_mem_vectorSpan F (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      change (basePoint Hfl + u.1) - (basePoint Hfl + v.1) ∈ _
      rw [show (basePoint Hfl + u.1) - (basePoint Hfl + v.1) = u.1 - v.1 by abel]
      exact ⟨u - v, vsub_mem_vectorSpan F hu hv, rfl⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (dirSubspace Hfl).subtype (Submodule.injective_subtype _)
      (vectorSpan F (⋂ k ∈ T', affineHyperplaneSet (arrRestrict A Hfl k))))
  rw [hmap] at hfin
  have hleH : finrank F
      (vectorSpan F (⋂ k ∈ T', affineHyperplaneSet (arrRestrict A Hfl k))) ≤
      finrank F (dirSubspace Hfl) := Submodule.finrank_le _
  dsimp only [Hfl] at hfin hdim hleH
  rw [← hfin, hcard]; omega

private lemma circuit_castSucc_iff {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (I' : Finset (Fin m)) :
    IsAffineCircuit (A ∘ Fin.castSucc) I' ↔ IsAffineCircuit A (I'.map Fin.castSuccEmb) := by
  have hinter_eq : ∀ J' : Finset (Fin m), (⋂ i ∈ J', affineHyperplaneSet ((A ∘ Fin.castSucc) i)) =
      (⋂ j ∈ J'.map Fin.castSuccEmb, affineHyperplaneSet (A j)) := fun J' ↦ by
    ext x; simp only [Set.mem_iInter, Finset.mem_map, Fin.coe_castSuccEmb, Function.comp_apply]
    exact ⟨fun h j ⟨i, hi, hij⟩ ↦ hij ▸ h i hi, fun h i hi ↦ h i.castSucc ⟨i, hi, rfl⟩⟩
  have hind : ∀ J' : Finset (Fin m),
      IsAffinelyIndep (A ∘ Fin.castSucc) J' ↔
        IsAffinelyIndep A (J'.map Fin.castSuccEmb) := fun J' ↦ by
    rw [isAffinelyIndep_def, isAffinelyIndep_def, hinter_eq J', Finset.card_map]
  refine and_congr (by rw [hinter_eq I']) (and_congr (not_congr (hind I'))
    ⟨fun h J hJ ↦ ?_, fun h J' hJ' ↦ ?_⟩)
  · have hJnot : Fin.last m ∉ J := fun hm ↦ by have h' := hJ.le hm; simp at h'
    let J' := J.preimage Fin.castSucc Fin.castSuccEmb.injective.injOn
    have hJeq : J'.map Fin.castSuccEmb = J := by
      ext j; cases j using Fin.lastCases with
      | last => simp [hJnot, J']
      | cast i =>
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        exact Finset.mem_preimage
    rw [← hJeq] at hJ ⊢
    exact (hind J').mp (h J' (Finset.map_ssubset_map.mp hJ))
  · exact (hind J').mpr (h _ (Finset.map_ssubset_map.mpr hJ'))

private lemma min_castSucc_eq {m : ℕ} (I' : Finset (Fin m)) (hI' : I'.Nonempty) :
    (I'.map Fin.castSuccEmb).min' hI'.map = (I'.min' hI').castSucc := le_antisymm
  (Finset.min'_le _ _ (Finset.mem_map_of_mem _ (Finset.min'_mem I' hI')))
  ((Finset.le_min'_iff _ _).mpr fun j hj ↦ by
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hj; exact Finset.min'_le I' i' hi')

private lemma card_affineNBCSet_filter_not_last {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F)
    (hmin_lt_last : ∀ {I : Finset (Fin (m + 1))} (hI : I.Nonempty),
      IsAffineCircuit A I → I.min' hI < Fin.last m) (k : ℕ) :
    ((affineNBCSet A inferInstance k).filter fun S ↦ Fin.last m ∉ S).card =
      (affineNBCSet (A ∘ Fin.castSucc) inferInstance k).card := by
  classical
  have hinter_eq : ∀ S' : Finset (Fin m), (⋂ i ∈ S', affineHyperplaneSet ((A ∘ Fin.castSucc) i)) =
      (⋂ j ∈ S'.map Fin.castSuccEmb, affineHyperplaneSet (A j)) := fun S' ↦ by
    ext x; simp only [Set.mem_iInter, Finset.mem_map, Fin.coe_castSuccEmb, Function.comp_apply]
    exact ⟨fun h j ⟨i, hi, hij⟩ ↦ hij ▸ h i hi, fun h i hi ↦ h i.castSucc ⟨i, hi, rfl⟩⟩
  refine (Finset.card_bij (fun S' _ ↦ S'.map Fin.castSuccEmb)
    (fun S' hS' ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun S hS ↦ ?_)).symm
  · simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
    obtain ⟨hcard, hne, hnbc⟩ := hS'
    refine ⟨⟨by simp [hcard], by rwa [← hinter_eq S'], fun B hB hBS ↦ ?_⟩, by simp⟩
    obtain ⟨I, hI, hIcirc, rfl⟩ := hB
    have hnot_last : Fin.last m ∉ I := fun hlast ↦ by
      have hmemS := hBS (Finset.mem_erase.mpr ⟨(hmin_lt_last hI hIcirc).ne', hlast⟩)
      simp at hmemS
    let I' := I.preimage Fin.castSucc Fin.castSuccEmb.injective.injOn
    have hIeq : I'.map Fin.castSuccEmb = I := by
      ext j; cases j using Fin.lastCases with
      | last => simp [hnot_last, I']
      | cast i =>
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        exact Finset.mem_preimage
    have hI'ne : I'.Nonempty := by
      obtain ⟨j, hj⟩ := hI; cases j using Fin.lastCases with
      | last => exact absurd hj hnot_last
      | cast i => exact ⟨i, Finset.mem_preimage.mpr hj⟩
    refine hnbc _ ⟨I', hI'ne, (circuit_castSucc_iff A I').mpr (hIeq.symm ▸ hIcirc), rfl⟩
      fun i hi ↦ ?_
    have hmin_eq : (I'.min' hI'ne).castSucc = I.min' hI := by
      have hm := min_castSucc_eq I' hI'ne; simpa [hIeq] using hm.symm
    have hiB : i.castSucc ∈ I.erase (I.min' hI) := by
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨fun h ↦ hi.1 (Fin.castSuccEmb.injective (h.trans hmin_eq.symm)),
        hIeq ▸ Finset.mem_map_of_mem _ hi.2⟩
    have hmemS := hBS hiB; simpa using hmemS
  · obtain ⟨hS', hnot⟩ := Finset.mem_filter.mp hS
    simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
    obtain ⟨hcard, hne, hnbc⟩ := hS'
    let S' := S.preimage Fin.castSucc Fin.castSuccEmb.injective.injOn
    have hSeq : S'.map Fin.castSuccEmb = S := by
      ext j; cases j using Fin.lastCases with
      | last => simp [hnot, S']
      | cast i =>
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        exact Finset.mem_preimage
    refine ⟨S', ⟨?_, by rwa [hinter_eq S', hSeq], fun B' hB' hB'S' ↦ ?_⟩, hSeq⟩
    · rw [← hSeq, Finset.card_map] at hcard; exact hcard
    · obtain ⟨I', hI', hI'circ, rfl⟩ := hB'
      have hmin_c : (I'.map Fin.castSuccEmb).min' hI'.map = (I'.min' hI').castSucc :=
        min_castSucc_eq I' hI'
      have hBeq : (I'.erase (I'.min' hI')).map Fin.castSuccEmb =
          (I'.map Fin.castSuccEmb).erase ((I'.map Fin.castSuccEmb).min' hI'.map) := by
        ext j; cases j using Fin.lastCases with
        | last => simp
        | cast i =>
          simp only [Finset.mem_map, Finset.mem_erase, Fin.coe_castSuccEmb, Fin.castSucc_inj]
          rw [hmin_c]
          exact ⟨fun ⟨a, ⟨hne, ha⟩, haj⟩ ↦
              ⟨fun h ↦ hne (haj.trans (Fin.castSucc_inj.mp h)), a, ha, haj⟩,
            fun ⟨hne, a, ha, haj⟩ ↦
              ⟨a, ⟨fun h ↦ hne (congrArg Fin.castSucc (haj.symm.trans h)), ha⟩, haj⟩⟩
      exact hnbc _ ⟨_, hI'.map, (circuit_castSucc_iff A I').mp hI'circ, rfl⟩
        (hSeq ▸ hBeq ▸ Finset.map_subset_map.mpr hB'S')

private lemma flatOfHyperplane_last_not_sub [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (hA : ¬ hasAmbientHyperplane A)
    (h_lin : (A (Fin.last m)).1 ≠ 0)
    (h_uniq : ∀ i : Fin m,
      affineHyperplaneSet (A i.castSucc) ≠ affineHyperplaneSet (A (Fin.last m)))
    (i : Fin m) :
    ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A i.castSucc) := by
  intro hsub
  obtain ⟨x₀, hx₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero h_lin (A (Fin.last m)).2
  have hx₀' : (A (Fin.last m)).1 x₀ = (A (Fin.last m)).2 := mem_affineHyperplaneSet_iff.mp hx₀
  have hxi : x₀ ∈ affineHyperplaneSet (A i.castSucc) := hsub hx₀
  by_cases hi0 : (A i.castSucc).1 = 0
  · rw [mem_affineHyperplaneSet_iff, hi0, LinearMap.zero_apply] at hxi
    exact hA ((hasAmbientHyperplane_def A).mpr ⟨i.castSucc, Prod.ext hi0 hxi.symm⟩)
  · apply h_uniq i (le_antisymm _ hsub)
    have hker_le : LinearMap.ker (A (Fin.last m)).1 ≤ LinearMap.ker (A i.castSucc).1 := by
      rw [← dirSubspace_flatOfHyperplane A (Fin.last m) h_lin]
      intro v hv; rw [mem_dirSubspace_iff, set_flatOfHyperplane] at hv
      have h1 := mem_affineHyperplaneSet_iff.mp (hsub hv)
      have hb := mem_affineHyperplaneSet_iff.mp
        (hsub (basePoint_mem (flatOfHyperplane A (Fin.last m) h_lin)))
      rw [map_add, hb] at h1
      exact LinearMap.mem_ker.mpr (add_left_cancel (h1.trans (add_zero _).symm))
    have hker_eq : LinearMap.ker (A (Fin.last m)).1 = LinearMap.ker (A i.castSucc).1 :=
      Submodule.eq_of_le_of_finrank_eq hker_le (by
        have h1 := finrank_dirSubspace_flatOfHyperplane A i.castSucc hi0
        have h2 := finrank_dirSubspace_flatOfHyperplane A (Fin.last m) h_lin
        rw [dirSubspace_flatOfHyperplane] at h1 h2; omega)
    have hH : (flatOfHyperplane A (Fin.last m) h_lin).set = affineHyperplaneSet (A (Fin.last m)) :=
      set_flatOfHyperplane A (Fin.last m) h_lin
    intro x hx; change x ∈ (flatOfHyperplane A (Fin.last m) h_lin).set
    rw [hH, mem_affineHyperplaneSet_iff]
    have hsub_ker : x - x₀ ∈ LinearMap.ker (A i.castSucc).1 := by
      rw [LinearMap.mem_ker, map_sub, mem_affineHyperplaneSet_iff.mp hx,
        mem_affineHyperplaneSet_iff.mp hxi, sub_self]
    rw [← hker_eq, LinearMap.mem_ker, map_sub, sub_eq_zero] at hsub_ker
    rw [hsub_ker, hx₀']

private lemma circuit_min_lt_last [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (h_lin : (A (Fin.last m)).1 ≠ 0)
    {I : Finset (Fin (m + 1))} (hI : I.Nonempty) (hIc : IsAffineCircuit A I) :
    I.min' hI < Fin.last m := by
  by_contra hge
  have heq : I.min' hI = Fin.last m := le_antisymm (Fin.le_last _) (not_lt.mp hge)
  have hIsing : I = {Fin.last m} := Finset.ext fun j ↦ ⟨fun hj ↦ Finset.mem_singleton.mpr
    (le_antisymm (Fin.le_last _) (heq ▸ Finset.min'_le I j hj)),
    fun hj ↦ Finset.mem_singleton.mp hj ▸ heq ▸ Finset.min'_mem I hI⟩
  rw [hIsing] at hIc; apply hIc.2.1
  rw [isAffinelyIndep_iff_linearIndependent]
  exact ⟨hIc.1, linearIndependent_unique_iff.mpr h_lin⟩

private lemma affineCircuit_inter_eq_inter_of_subset [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} {I B : Finset ι}
    (hIc : IsAffineCircuit A I) (hBI : B ⊆ I) (hBind : IsAffinelyIndep A B)
    (hcard : B.card + 1 = I.card) :
    (⋂ j ∈ I, affineHyperplaneSet (A j)) = ⋂ j ∈ B, affineHyperplaneSet (A j) := by
  classical
  refine Set.Subset.antisymm (Set.biInter_subset_biInter_left hBI) fun x hx ↦ ?_
  have hle : (⨅ j ∈ I, LinearMap.ker (A j).1) ≤ ⨅ j ∈ B, LinearMap.ker (A j).1 :=
    le_iInf₂ fun j hj ↦ iInf₂_le j (hBI hj)
  have hker_eq : (⨅ j ∈ I, LinearMap.ker (A j).1) = ⨅ j ∈ B, LinearMap.ker (A j).1 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset hBI]; omega : 0 < (I \ B).card)
    have hIB : I = insert i₀ B := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (Finset.mem_sdiff.mp hi₀).1 hBI)
      (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi₀).2, hcard])).symm
    have hinfI : (⨅ j ∈ I, LinearMap.ker (A j).1) =
        LinearMap.ker (A i₀).1 ⊓ (⨅ j ∈ B, LinearMap.ker (A j).1) := by
      rw [hIB]; ext v; simp
    have hdiff : finrank F ↥(⨅ j ∈ B, LinearMap.ker (A j).1) ≤
        finrank F ↥(⨅ j ∈ I, LinearMap.ker (A j).1) + 1 := by
      rw [hinfI]
      by_cases hsub : (⨅ j ∈ B, LinearMap.ker (A j).1) ≤ LinearMap.ker (A i₀).1
      · rw [inf_of_le_right hsub]; omega
      · have := finrank_ker_inf_eq_pred_of_not_le (A i₀).1 _ hsub; omega
    have h1 : finrank F V - finrank F ↥(⨅ j ∈ B, LinearMap.ker (A j).1) = B.card :=
      (finrank_sub_iInf_ker_eq_card_iff (fun j ↦ (A j).1) B).mpr
        ((isAffinelyIndep_iff_linearIndependent A B).mp hBind).2
    have h2 : ¬ (finrank F V - finrank F ↥(⨅ j ∈ I, LinearMap.ker (A j).1) = I.card) := fun h ↦
      hIc.2.1 ((isAffinelyIndep_iff_linearIndependent A I).mpr
        ⟨hIc.1, (finrank_sub_iInf_ker_eq_card_iff (fun j ↦ (A j).1) I).mp h⟩)
    have hle1 := Submodule.finrank_mono hle
    have hle2 : finrank F ↥(⨅ j ∈ B, LinearMap.ker (A j).1) ≤ finrank F V := Submodule.finrank_le _
    omega
  obtain ⟨y₀, hy₀⟩ := hIc.1
  have hx_ker : x - y₀ ∈ ⨅ j ∈ I, LinearMap.ker (A j).1 := by
    rw [hker_eq, Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro hj
    rw [LinearMap.mem_ker, map_sub,
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx j hj),
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hy₀ j (hBI hj)),
      sub_self]
  refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
  rw [Submodule.mem_iInf] at hx_ker
  have hj_ker : (A j).1 (x - y₀) = 0 := LinearMap.mem_ker.mp
    ((Submodule.mem_iInf (fun _ : j ∈ I ↦ LinearMap.ker (A j).1)).mp (hx_ker j) hj)
  rw [map_sub, sub_eq_zero] at hj_ker
  rw [mem_affineHyperplaneSet_iff, hj_ker]
  exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hy₀ j hj)

/-- Deletion–restriction recurrence for `affineNBCSet` on `Fin (m + 1)` w.r.t. the standard
linear order when `(A (Fin.last m)).1 ≠ 0` and `H_{last}` duplicates no earlier hyperplane
(Section 4.1). -/
theorem card_affineNBCSet_eq_add_restrict [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (hA : ¬ hasAmbientHyperplane A)
    (h_lin : (A (Fin.last m)).1 ≠ 0)
    (h_uniq : ∀ i : Fin m,
      affineHyperplaneSet (A i.castSucc) ≠ affineHyperplaneSet (A (Fin.last m)))
    [Fintype {j : Fin (m + 1) //
      ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A j)}]
    (k : ℕ) :
    (affineNBCSet A inferInstance k).card =
      (affineNBCSet (A ∘ Fin.castSucc) inferInstance k).card +
        if 1 ≤ k then
          (affineNBCSet (arrRestrict A (flatOfHyperplane A (Fin.last m) h_lin))
            inferInstance (k - 1)).card
        else 0 := by
  classical
  let Hfl := flatOfHyperplane A (Fin.last m) h_lin
  have h_not_sub := flatOfHyperplane_last_not_sub A hA h_lin h_uniq
  have hmin_lt := fun {I : Finset (Fin (m + 1))} (hI : I.Nonempty) (hIc : IsAffineCircuit A I) ↦
    circuit_min_lt_last A h_lin hI hIc
  have hsplit : (affineNBCSet A inferInstance k).card =
      ((affineNBCSet A inferInstance k).filter fun S ↦ Fin.last m ∉ S).card +
        ((affineNBCSet A inferInstance k).filter fun S ↦ Fin.last m ∈ S).card :=
    (Finset.card_filter_add_card_filter_not
      (fun S : Finset (Fin (m + 1)) ↦ Fin.last m ∈ S)).symm.trans (Nat.add_comm _ _)
  rw [hsplit, card_affineNBCSet_filter_not_last A hmin_lt k]; congr 1
  by_cases hk1 : 1 ≤ k
  · simp only [hk1, ↓reduceIte]
    refine (Finset.card_bij
      (fun T' _ ↦ insert (Fin.last m) (T'.image Subtype.val))
      (fun T' hT' ↦ ?_) (fun T₁ _ T₂ _ h ↦ ?_) (fun S hS ↦ ?_)).symm
    · simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT' ⊢
      obtain ⟨hcard, hne, hnbc⟩ := hT'
      have hnot_last : Fin.last m ∉ T'.image Subtype.val := by
        rw [Finset.mem_image]; rintro ⟨r, _, hr⟩; exact r.2 (by rw [hr, set_flatOfHyperplane])
      refine ⟨⟨?_, ?_, fun B hB hBS ↦ ?_⟩, Finset.mem_insert_self _ _⟩
      · rw [Finset.card_insert_of_notMem hnot_last, Finset.card_image_of_injective _
          Subtype.val_injective, hcard]; omega
      · obtain ⟨v, hv⟩ := hne
        refine ⟨basePoint Hfl + v.1, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · exact (mem_affineFlat_set_iff_add_dirSubspace Hfl).mpr ⟨v, rfl⟩
        · obtain ⟨r, hrT, rfl⟩ := Finset.mem_image.mp hjT
          exact mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv r hrT)
      · obtain ⟨I, hI, hIcirc, rfl⟩ := hB
        have hmin_lt' := hmin_lt hI hIcirc
        by_cases hlastI : Fin.last m ∈ I
        · let I₀ := I.erase (Fin.last m)
          have hI₀_not_sub : ∀ j ∈ I₀, ¬ Hfl.set ⊆ affineHyperplaneSet (A j) := fun j hj ↦ by
            obtain ⟨hne_l, _⟩ := Finset.mem_erase.mp hj
            cases j using Fin.lastCases with
            | last => exact absurd rfl hne_l
            | cast i => exact h_not_sub i
          let I₀' : Finset {j : Fin (m + 1) // ¬ Hfl.set ⊆ affineHyperplaneSet (A j)} :=
            I₀.attach.image fun j ↦ ⟨j.1, hI₀_not_sub j.1 j.2⟩
          have hI₀eq : I₀'.image Subtype.val = I₀ := by
            ext j; simp only [I₀', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Subtype.mk.injEq]
            exact ⟨fun ⟨a, _, ⟨a₁, haI, ha1⟩, hja⟩ ↦ hja ▸ ha1 ▸ haI,
              fun hj ↦ ⟨j, hI₀_not_sub j hj, ⟨j, hj, rfl⟩, rfl⟩⟩
          have hIeq : insert (Fin.last m) (I₀'.image Subtype.val) = I := by
            rw [hI₀eq]; exact Finset.insert_erase hlastI
          have hI₀'dep : ¬ IsAffinelyIndep (arrRestrict A Hfl) I₀' := fun hind ↦
            hIcirc.2.1 (hIeq ▸ (isAffinelyIndep_insert_last_iff A h_lin I₀').mp hind)
          have hI₀'ne : (⋂ r ∈ I₀', affineHyperplaneSet (arrRestrict A Hfl r)).Nonempty := by
            obtain ⟨x, hx⟩ := hIcirc.1; rw [← hIeq] at hx
            obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Hfl).mp
              (Set.mem_iInter₂.mp hx (Fin.last m) (Finset.mem_insert_self _ _))
            refine ⟨v, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
            rw [mem_affineHyperplaneSet_arrRestrict]
            exact Set.mem_iInter₂.mp hx r.1
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))
          obtain ⟨C', hC'sub, hC'circ⟩ :=
            exists_circuit_subset_of_not_isAffinelyIndep hI₀'ne hI₀'dep
          have hC'ne : C'.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
            exact hC'circ.2.1 (isAffinelyIndep_empty _)
          refine hnbc (C'.erase (C'.min' hC'ne))
            ⟨C', hC'ne, hC'circ, by ext x; simp only [Finset.mem_erase]⟩ fun r hr ↦ ?_
          obtain ⟨hne_c, hrC⟩ := Finset.mem_erase.mp hr
          have hrI₀ : r.1 ∈ I₀ := hI₀eq ▸ Finset.mem_image_of_mem _ (hC'sub hrC)
          obtain ⟨hne_l, hrI⟩ := Finset.mem_erase.mp hrI₀
          have hne_i₀ : r.1 ≠ I.min' hI := fun h ↦ hne_c (le_antisymm
            ((Finset.le_min'_iff _ _).mpr fun s hs ↦ by
              change r.1 ≤ s.1; rw [h]
              have hsI₀ : s.1 ∈ I₀ := hI₀eq ▸ Finset.mem_image_of_mem _ (hC'sub hs)
              exact Finset.min'_le I s.1 (Finset.mem_of_mem_erase hsI₀))
            (Finset.min'_le C' r hrC))
          obtain ⟨r', hr'T', hr'eq⟩ := Finset.mem_image.mp
            ((Finset.mem_insert.mp (hBS (Finset.mem_erase.mpr ⟨hne_i₀, hrI⟩))).resolve_left hne_l)
          exact Subtype.ext hr'eq ▸ hr'T'
        · have hBsubT : I.erase (I.min' hI) ⊆ T'.image Subtype.val := fun j hj ↦ by
            have hnel : j ≠ Fin.last m := fun h ↦ hlastI (h ▸ Finset.mem_of_mem_erase hj)
            exact (Finset.mem_insert.mp (hBS hj)).resolve_left hnel
          have hI_not_sub : ∀ j ∈ I, ¬ Hfl.set ⊆ affineHyperplaneSet (A j) := fun j hj ↦ by
            cases j using Fin.lastCases with
            | last => exact absurd hj hlastI
            | cast i => exact h_not_sub i
          let I' : Finset {j : Fin (m + 1) // ¬ Hfl.set ⊆ affineHyperplaneSet (A j)} :=
            I.attach.image fun j ↦ ⟨j.1, hI_not_sub j.1 j.2⟩
          have hI'img : I'.image Subtype.val = I := by
            ext j; simp only [I', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Subtype.mk.injEq]
            exact ⟨fun ⟨a, _, ⟨a₁, haI, ha1⟩, hja⟩ ↦ hja ▸ ha1 ▸ haI,
              fun hj ↦ ⟨j, hI_not_sub j hj, ⟨j, hj, rfl⟩, rfl⟩⟩
          have hI'ne : (⋂ r ∈ I', affineHyperplaneSet (arrRestrict A Hfl r)).Nonempty := by
            obtain ⟨v, hv⟩ := hne
            refine ⟨v, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
            rw [mem_affineHyperplaneSet_arrRestrict]
            have hxB : basePoint Hfl + v.1 ∈
                ⋂ j ∈ I.erase (I.min' hI), affineHyperplaneSet (A j) := by
              refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
              obtain ⟨r', hr'T, hr'eq⟩ := Finset.mem_image.mp (hBsubT hj)
              exact hr'eq ▸ mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv r' hr'T)
            have hmin_mem : I.min' hI ∈ I := Finset.min'_mem I hI
            have her_eq : (I.erase (I.min' hI)).card + 1 = I.card := by
              rw [Finset.card_erase_of_mem hmin_mem]; have := Finset.card_pos.mpr hI; omega
            rw [← affineCircuit_inter_eq_inter_of_subset hIcirc (Finset.erase_subset _ _)
              (hIcirc.2.2 _ (Finset.erase_ssubset hmin_mem)) her_eq] at hxB
            exact Set.mem_iInter₂.mp hxB r.1 (hI'img ▸ Finset.mem_image_of_mem _ hr)
          have hI'dep : ¬ IsAffinelyIndep (arrRestrict A Hfl) I' := fun hind ↦
            hIcirc.2.1
              (isAffinelyIndep_subset ((isAffinelyIndep_insert_last_iff A h_lin I').mp hind)
                (hI'img ▸ Finset.subset_insert _ _))
          obtain ⟨C', hC'sub, hC'circ⟩ :=
            exists_circuit_subset_of_not_isAffinelyIndep hI'ne hI'dep
          have hC'ne : C'.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
            exact hC'circ.2.1 (isAffinelyIndep_empty _)
          refine hnbc (C'.erase (C'.min' hC'ne))
            ⟨C', hC'ne, hC'circ, by ext x; simp only [Finset.mem_erase]⟩ fun r hr ↦ ?_
          obtain ⟨hne_m, hrC⟩ := Finset.mem_erase.mp hr
          have hrI : r.1 ∈ I := hI'img ▸ Finset.mem_image_of_mem _ (hC'sub hrC)
          have hne_i₀ : r.1 ≠ I.min' hI := fun h ↦ hne_m (le_antisymm
            ((Finset.le_min'_iff _ _).mpr fun s hs ↦ by
              change r.1 ≤ s.1; rw [h]
              exact Finset.min'_le I s.1 (hI'img ▸ Finset.mem_image_of_mem _ (hC'sub hs)))
            (Finset.min'_le C' r hrC))
          obtain ⟨r', hr'T', hr'eq⟩ := Finset.mem_image.mp
            (hBsubT (Finset.mem_erase.mpr ⟨hne_i₀, hrI⟩))
          exact Subtype.ext hr'eq ▸ hr'T'
    · ext r; constructor
      · intro hr
        rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hr)) with hlast | hmem'
        · exact absurd hlast fun h' ↦ r.2 (by rw [h', set_flatOfHyperplane])
        · obtain ⟨r₂, hr₂, hr₂eq⟩ := Finset.mem_image.mp hmem'
          exact Subtype.ext hr₂eq ▸ hr₂
      · intro hr
        rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hr)) with hlast | hmem'
        · exact absurd hlast fun h' ↦ r.2 (by rw [h', set_flatOfHyperplane])
        · obtain ⟨r₁, hr₁, hr₁eq⟩ := Finset.mem_image.mp hmem'
          exact Subtype.ext hr₁eq ▸ hr₁
    · obtain ⟨hS', hlastS⟩ := Finset.mem_filter.mp hS
      simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
      obtain ⟨hcard, hne, hnbc⟩ := hS'
      let S₀ := S.erase (Fin.last m)
      have hS₀_sub : ∀ j ∈ S₀, ¬ Hfl.set ⊆ affineHyperplaneSet (A j) := fun j hj ↦ by
        obtain ⟨hne_l, _⟩ := Finset.mem_erase.mp hj
        cases j using Fin.lastCases with
        | last => exact absurd rfl hne_l
        | cast i => exact h_not_sub i
      let T' : Finset {j : Fin (m + 1) // ¬ Hfl.set ⊆ affineHyperplaneSet (A j)} :=
        S₀.attach.image fun j ↦ ⟨j.1, hS₀_sub j.1 j.2⟩
      have hTeq : insert (Fin.last m) (T'.image Subtype.val) = S := by
        have himg : T'.image Subtype.val = S₀ := by
          ext j; simp only [T', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Subtype.mk.injEq]
          exact ⟨fun ⟨a, _, ⟨a₁, haS, ha1⟩, hja⟩ ↦ hja ▸ ha1 ▸ haS,
            fun hj ↦ ⟨j, hS₀_sub j hj, ⟨j, hj, rfl⟩, rfl⟩⟩
        rw [himg]; exact Finset.insert_erase hlastS
      refine ⟨T', ⟨?_, ?_, fun B' hB' hB'T' ↦ ?_⟩, hTeq⟩
      · have hnot_last : Fin.last m ∉ T'.image Subtype.val := by
          rw [Finset.mem_image]; rintro ⟨r, _, hr⟩; exact r.2 (by rw [hr, set_flatOfHyperplane])
        have hcard' := hcard
        rw [← hTeq, Finset.card_insert_of_notMem hnot_last,
          Finset.card_image_of_injective _ Subtype.val_injective] at hcard'
        omega
      · obtain ⟨x, hx⟩ := hne; rw [← hTeq] at hx
        obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Hfl).mp
          (Set.mem_iInter₂.mp hx (Fin.last m) (Finset.mem_insert_self _ _))
        refine ⟨v, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
        rw [mem_affineHyperplaneSet_arrRestrict]
        exact Set.mem_iInter₂.mp hx r.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))
      · obtain ⟨C', hC', hC'circ, rfl⟩ := hB'
        let C := insert (Fin.last m) (C'.image Subtype.val)
        have hCne : C.Nonempty := Finset.insert_nonempty _ _
        have hCimg_ne : (⋂ j ∈ C'.image Subtype.val, affineHyperplaneSet (A j)).Nonempty := by
          obtain ⟨v, hv⟩ := hC'circ.1
          refine ⟨basePoint Hfl + v.1, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
          obtain ⟨r, hrC, rfl⟩ := Finset.mem_image.mp hj
          exact mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv r hrC)
        have hCimg_proper : ∀ J ⊂ C'.image Subtype.val, IsAffinelyIndep A J := fun J hJ ↦ by
          have hJsub := (Finset.ssubset_iff_subset_ne.mp hJ).1
          let J' : Finset {i //
              ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A i)} :=
            J.preimage Subtype.val Subtype.val_injective.injOn
          have hJeq : J'.image Subtype.val = J := by
            ext j; simp only [J', Finset.mem_image, Finset.mem_preimage]
            refine ⟨fun ⟨r, hr, hrj⟩ ↦ hrj ▸ hr, fun hj ↦ ?_⟩
            obtain ⟨r, _, hrj⟩ := Finset.mem_image.mp (hJsub hj)
            exact ⟨r, hrj.symm ▸ hj, hrj⟩
          have hJ'sub : J' ⊂ C' := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun r hr ↦ ?_, fun heq ↦ hJ.ne (by rw [← hJeq, heq])⟩
            obtain ⟨r₁, hr₁C, hr₁eq⟩ := Finset.mem_image.mp (hJsub (Finset.mem_preimage.mp hr))
            exact Subtype.ext hr₁eq ▸ hr₁C
          exact isAffinelyIndep_subset ((isAffinelyIndep_insert_last_iff A h_lin J').mp
            (hC'circ.2.2 J' hJ'sub)) (by rw [← hJeq]; exact Finset.subset_insert _ _)
        by_cases hCimg_ind : IsAffinelyIndep A (C'.image Subtype.val)
        · have hCcirc : IsAffineCircuit A C := by
            refine ⟨?_,
              fun hind ↦ hC'circ.2.1 ((isAffinelyIndep_insert_last_iff A h_lin C').mpr hind),
              fun J hJ ↦ ?_⟩
            · obtain ⟨v, hv⟩ := hC'circ.1
              refine ⟨basePoint Hfl + v.1, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hjC
              · exact (mem_affineFlat_set_iff_add_dirSubspace Hfl).mpr ⟨v, rfl⟩
              · obtain ⟨r, hrC, rfl⟩ := Finset.mem_image.mp hjC
                exact mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv r hrC)
            · have hJsub := (Finset.ssubset_iff_subset_ne.mp hJ).1
              by_cases hlastJ : Fin.last m ∈ J
              · let J' : Finset {i //
                    ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A i)} :=
                  (J.erase (Fin.last m)).preimage Subtype.val Subtype.val_injective.injOn
                have hJeq : insert (Fin.last m) (J'.image Subtype.val) = J := by
                  have himg : J'.image Subtype.val = J.erase (Fin.last m) := by
                    ext j; simp only [J', Finset.mem_image, Finset.mem_preimage]
                    refine ⟨fun ⟨r, hr, hrj⟩ ↦ hrj ▸ hr, fun hj ↦ ?_⟩
                    obtain ⟨hne_l, hjJ⟩ := Finset.mem_erase.mp hj
                    obtain ⟨r, _, hrj⟩ := Finset.mem_image.mp
                      ((Finset.mem_insert.mp (hJsub hjJ)).resolve_left hne_l)
                    exact ⟨r, hrj.symm ▸ hj, hrj⟩
                  rw [himg]; exact Finset.insert_erase hlastJ
                have hJ'sub : J' ⊂ C' := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun r hr ↦ ?_, fun heq ↦ hJ.ne (by rw [← hJeq, heq])⟩
                  have hrJ := Finset.mem_erase.mp (Finset.mem_preimage.mp hr)
                  obtain ⟨r₁, hr₁C, hr₁eq⟩ := Finset.mem_image.mp
                    ((Finset.mem_insert.mp (hJsub hrJ.2)).resolve_left hrJ.1)
                  exact Subtype.ext hr₁eq ▸ hr₁C
                rw [← hJeq]
                exact (isAffinelyIndep_insert_last_iff A h_lin J').mp (hC'circ.2.2 J' hJ'sub)
              · exact isAffinelyIndep_subset hCimg_ind fun j hj ↦
                  (Finset.mem_insert.mp (hJsub hj)).resolve_left fun h ↦ hlastJ (h ▸ hj)
          have hCmin : C.min' hCne = (C'.min' hC').1 := le_antisymm
            (Finset.min'_le C _ (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.min'_mem C' hC'))))
            ((Finset.le_min'_iff _ _).mpr fun j hj ↦ by
              rcases Finset.mem_insert.mp hj with rfl | hjC
              · exact Fin.le_last _
              · obtain ⟨r, hrC, rfl⟩ := Finset.mem_image.mp hjC; exact Finset.min'_le C' r hrC)
          have hBeq : insert (Fin.last m) ((C'.erase (C'.min' hC')).image Subtype.val) =
              C.erase (C.min' hCne) := by
            ext j; simp only [C, hCmin, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            refine ⟨?_, ?_⟩
            · rintro (rfl | ⟨r, ⟨hne, hr⟩, rfl⟩)
              · refine ⟨fun h ↦ ?_, Or.inl rfl⟩
                have hr := (C'.min' hC').2; rw [← h, set_flatOfHyperplane] at hr
                exact hr subset_rfl
              · exact ⟨fun h ↦ hne (Subtype.ext h), Or.inr ⟨r, hr, rfl⟩⟩
            · rintro ⟨hne, rfl | ⟨r, hr, rfl⟩⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨r, ⟨fun h ↦ hne (congrArg Subtype.val h), hr⟩, rfl⟩
          have hB'T'_cls : C'.erase (C'.min' hC') ⊆ T' := by
            convert hB'T'
          exact hnbc _ ⟨C, hCne, hCcirc, rfl⟩
            (hTeq ▸ hBeq ▸ Finset.insert_subset_insert _ (Finset.image_subset_image hB'T'_cls))
        · have hCimg_circ : IsAffineCircuit A (C'.image Subtype.val) :=
            ⟨hCimg_ne, hCimg_ind, hCimg_proper⟩
          have hCimg_ne' : (C'.image Subtype.val).Nonempty := hC'.image (f := Subtype.val)
          have hCimg_min : (C'.image Subtype.val).min' hCimg_ne' = (C'.min' hC').1 := le_antisymm
            (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem C' hC')))
            ((Finset.le_min'_iff _ _).mpr fun j hj ↦ by
              obtain ⟨r, hrC, rfl⟩ := Finset.mem_image.mp hj; exact Finset.min'_le C' r hrC)
          have hBeq : ((C'.erase (C'.min' hC')).image Subtype.val) =
              (C'.image Subtype.val).erase ((C'.image Subtype.val).min' hCimg_ne') := by
            ext j; simp only [hCimg_min, Finset.mem_image, Finset.mem_erase]
            exact ⟨fun ⟨r, ⟨hne, hr⟩, hrj⟩ ↦ ⟨fun h ↦ hne (Subtype.ext (hrj.trans h)), r, hr, hrj⟩,
              fun ⟨hne, r, hr, hrj⟩ ↦ ⟨r, ⟨fun h ↦ hne (hrj ▸ congrArg Subtype.val h), hr⟩, hrj⟩⟩
          have hB'T'_cls : C'.erase (C'.min' hC') ⊆ T' := by
            convert hB'T'
          have hsub1 :
              (C'.image Subtype.val).erase ((C'.image Subtype.val).min' hCimg_ne') ⊆ S := by
            rw [← hBeq, ← hTeq]
            exact (Finset.image_subset_image hB'T'_cls).trans (Finset.subset_insert _ _)
          exact hnbc _ ⟨_, hCimg_ne', hCimg_circ, rfl⟩ hsub1
  · have hk0 : k = 0 := by omega
    subst hk0; simp [affineNBCSet]

private lemma card_affineNBCSet_eq_castSucc_of_degenerate [Module.Finite F V] {m : ℕ}
    (A : Fin (m + 1) → (V →ₗ[F] F) × F) (hA : ¬ hasAmbientHyperplane A)
    (hdeg : (A (Fin.last m)).1 = 0 ∨
      ∃ i : Fin m, affineHyperplaneSet (A i.castSucc) = affineHyperplaneSet (A (Fin.last m)))
    (k : ℕ) :
    (affineNBCSet A inferInstance k).card =
      (affineNBCSet (A ∘ Fin.castSucc) inferInstance k).card := by
  classical
  have hnot_last_S : ∀ S ∈ affineNBCSet A inferInstance k, Fin.last m ∉ S := by
    intro S hS hlast
    simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨_, hne, hnbc⟩ := hS
    rcases hdeg with hlin0 | ⟨i₀, heq⟩
    · have hc0 : (A (Fin.last m)).2 ≠ 0 := fun hc0 ↦
        hA ((hasAmbientHyperplane_def A).mpr ⟨Fin.last m, Prod.ext hlin0 hc0⟩)
      obtain ⟨x, hx⟩ := hne
      have hx' := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx (Fin.last m) hlast)
      rw [hlin0, LinearMap.zero_apply] at hx'
      exact hc0 hx'.symm
    · have hlin_last : (A (Fin.last m)).1 ≠ 0 := fun hlin0 ↦ by
        have hc0 : (A (Fin.last m)).2 ≠ 0 := fun hc0 ↦
          hA ((hasAmbientHyperplane_def A).mpr ⟨Fin.last m, Prod.ext hlin0 hc0⟩)
        obtain ⟨x, hx⟩ := hne
        have hx' := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx (Fin.last m) hlast)
        rw [hlin0, LinearMap.zero_apply] at hx'
        exact hc0 hx'.symm
      let I : Finset (Fin (m + 1)) := {i₀.castSucc, Fin.last m}
      have hne_idx : i₀.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i₀
      have hI_int : (⋂ j ∈ I, affineHyperplaneSet (A j)) =
          affineHyperplaneSet (A (Fin.last m)) := by
        ext x; simp [I, heq]
      have hIcirc : IsAffineCircuit A I := by
        refine ⟨?_, fun hind ↦ ?_, fun J hJ ↦ ?_⟩
        · rw [hI_int]; exact nonempty_affineHyperplaneSet_of_ne_zero hlin_last (A (Fin.last m)).2
        · have hdim := hind.2
          rw [hI_int, ← set_flatOfHyperplane A (Fin.last m) hlin_last, ← affineFlatDim_def,
            ← finrank_dirSubspace_eq, Finset.card_pair hne_idx] at hdim
          have h1 := finrank_dirSubspace_flatOfHyperplane A (Fin.last m) hlin_last
          omega
        · rw [Finset.ssubset_iff_subset_ne] at hJ
          have hJle : J.card ≤ 1 := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr hJ)
            rw [Finset.card_pair hne_idx] at this; omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJle with hc0 | hc1
          · rw [Finset.card_eq_zero.mp hc0]; exact isAffinelyIndep_empty A
          · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
            rw [isAffinelyIndep_iff_linearIndependent]
            have hjI := hJ.1 (Finset.mem_singleton_self j)
            have hj_lin : (A j).1 ≠ 0 := fun h0 ↦ by
              rcases Finset.mem_insert.mp hjI with rfl | hj'
              · have hc0 : (A i₀.castSucc).2 ≠ 0 := fun hc0 ↦
                  hA ((hasAmbientHyperplane_def A).mpr ⟨i₀.castSucc, Prod.ext h0 hc0⟩)
                obtain ⟨x, hx⟩ :=
                  nonempty_affineHyperplaneSet_of_ne_zero hlin_last (A (Fin.last m)).2
                rw [← heq, mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply] at hx
                exact hc0 hx.symm
              · rw [Finset.mem_singleton.mp hj'] at h0; exact hlin_last h0
            exact ⟨by simpa using nonempty_affineHyperplaneSet_of_ne_zero hj_lin (A j).2,
              linearIndependent_unique_iff.mpr hj_lin⟩
      have hIne : I.Nonempty := Finset.insert_nonempty _ _
      have hmin : I.min' hIne = i₀.castSucc := le_antisymm
        (Finset.min'_le I _ (Finset.mem_insert_self _ _))
        ((Finset.le_min'_iff I _).mpr fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hj']; exact Fin.le_last _)
      have hBeq : I.erase (I.min' hIne) = {Fin.last m} := by
        rw [hmin]; ext j; simp [I]
      exact hnbc {Fin.last m} ⟨I, hIne, hIcirc, hBeq.symm⟩ (Finset.singleton_subset_iff.mpr hlast)
  have hmin_lt_last : ∀ {I : Finset (Fin (m + 1))} (hI : I.Nonempty),
      IsAffineCircuit A I → I.min' hI < Fin.last m := by
    intro I hI hIc
    by_cases hlt : I.min' hI < Fin.last m
    · exact hlt
    · have heq : I.min' hI = Fin.last m := le_antisymm (Fin.le_last _) (not_lt.mp hlt)
      have hIsing : I = {Fin.last m} := Finset.ext fun j ↦ ⟨fun hj ↦ Finset.mem_singleton.mpr
        (le_antisymm (Fin.le_last _) (heq ▸ Finset.min'_le I j hj)),
        fun hj ↦ Finset.mem_singleton.mp hj ▸ heq ▸ Finset.min'_mem I hI⟩
      have h0 : (A (Fin.last m)).1 = 0 := by
        by_contra hlin_last
        exact hlt (circuit_min_lt_last A hlin_last hI hIc)
      rw [hIsing] at hIc
      have hc0 : (A (Fin.last m)).2 ≠ 0 := fun hc0 ↦
        hA ((hasAmbientHyperplane_def A).mpr ⟨Fin.last m, Prod.ext h0 hc0⟩)
      obtain ⟨x, hx⟩ := hIc.1
      have hx' := mem_affineHyperplaneSet_iff.mp
        (Set.mem_iInter₂.mp hx (Fin.last m) (Finset.mem_singleton_self _))
      rw [h0, LinearMap.zero_apply] at hx'
      exact absurd hx'.symm hc0
  have hfilt : (affineNBCSet A inferInstance k).filter (fun S ↦ Fin.last m ∉ S) =
      affineNBCSet A inferInstance k :=
    Finset.filter_true_of_mem hnot_last_S
  rw [← hfilt]
  exact card_affineNBCSet_filter_not_last A hmin_lt_last k

private noncomputable def orderIsoUnivOfLinearOrder {α : Type*} [Fintype α] (ord : LinearOrder α) :
    @OrderIso (Fin (Fintype.card α)) α inferInstance ord.toLE :=
  let e0 := @Finset.univ.orderIsoOfFin α ord (Fintype.card α) (@Finset.card_univ α _)
  { toFun := fun i ↦ (e0 i).1
    invFun := fun x ↦ e0.symm ⟨x, Finset.mem_univ x⟩
    left_inv := fun i ↦ e0.symm_apply_apply i
    right_inv := fun x ↦ congrArg Subtype.val (e0.apply_symm_apply ⟨x, Finset.mem_univ x⟩)
    map_rel_iff' := @OrderIso.le_iff_le _ _ inferInstance (@Subtype.instLE α ord.toLE _) e0 }

private noncomputable def orderIsoSubtypeFin {α : Type*} [Fintype α] [LinearOrder α] :
    @OrderIso (Fin (Fintype.card α)) α inferInstance inferInstance :=
  orderIsoUnivOfLinearOrder inferInstance

private lemma affine_nbc_fin_aux :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
      (A : Fin m → (V →ₗ[F] F) × F) (k : ℕ),
      k ≤ finrank F V → whitneyFirstUnsigned A k = (affineNBCSet A inferInstance k).card
  | 0, V, _, _, _, A, k, hk => by
    have hnotA : ¬ hasAmbientHyperplane A := by
      rw [hasAmbientHyperplane_def]; rintro ⟨i, _⟩; exact Fin.elim0 i
    rw [whitneyFirstUnsigned_def, charPolyExt_of_not_hasAmbientHyperplane hnotA,
      charPolyAffine_empty, Polynomial.coeff_X_pow]
    cases k with
    | zero =>
      simp only [tsub_zero, ↓reduceIte, Int.natAbs_one]
      have huniv : affineNBCSet A inferInstance 0 = {∅} := by
        ext S; simp only [affineNBCSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.card_eq_zero]
        refine ⟨fun ⟨h0, _, _⟩ ↦ h0, fun h0 ↦ ⟨h0, ⟨0, by simp [h0]⟩, ?_⟩⟩
        rintro B ⟨I, hI, _, _⟩ _; obtain ⟨i, _⟩ := hI; exact Fin.elim0 i
      rw [huniv, Finset.card_singleton]
    | succ k' =>
      have hne : finrank F V - (k' + 1) ≠ finrank F V := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Int.natAbs_zero]
      symm; simp only [affineNBCSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_true_left]
      intro S ⟨hcard, _, _⟩
      have hle : S.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ S
      simp only [Fintype.card_fin] at hle; omega
  | m + 1, V, _, _, _, A, k, hk => by
    by_cases hA : hasAmbientHyperplane A
    · rw [whitneyFirstUnsigned_def, charPolyExt_of_hasAmbientHyperplane hA]
      simp only [Polynomial.coeff_zero, Int.natAbs_zero]
      obtain ⟨i₀, hi₀⟩ := (hasAmbientHyperplane_def A).mp hA
      have huniv : affineHyperplaneSet (A i₀) = Set.univ := by
        ext x; simp [mem_affineHyperplaneSet_iff, hi₀]
      have htop : vectorSpan F
          (⋂ i ∈ ({i₀} : Finset (Fin (m + 1))), affineHyperplaneSet (A i)) = ⊤ := by
        simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, huniv]
        exact Submodule.eq_top_iff'.mpr fun v ↦ by
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan F (Set.mem_univ v) (Set.mem_univ (0 : V))
      have hcirc : IsAffineCircuit A {i₀} :=
        ⟨⟨0, by simp [huniv]⟩,
          fun h ↦ by
            have h2 := h.2
            rw [htop, finrank_top, Finset.card_singleton, Nat.sub_self] at h2; omega,
          fun J hJ ↦ by
            rw [Finset.ssubset_singleton_iff] at hJ; subst hJ; exact isAffinelyIndep_empty A⟩
      symm; simp only [affineNBCSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_true_left]
      intro S ⟨_, _, hnbc⟩
      exact hnbc ∅ ⟨{i₀}, Finset.singleton_nonempty i₀, hcirc, by simp⟩ (Finset.empty_subset S)
    · by_cases hdeg : (A (Fin.last m)).1 = 0 ∨
          ∃ i : Fin m, affineHyperplaneSet (A i.castSucc) = affineHyperplaneSet (A (Fin.last m))
      · have hA' : ¬ hasAmbientHyperplane (A ∘ Fin.castSucc) := fun h ↦
          hA (by
            obtain ⟨i, hi⟩ := (hasAmbientHyperplane_def _).mp h
            exact (hasAmbientHyperplane_def A).mpr ⟨i.castSucc, hi⟩)
        rw [whitneyFirstUnsigned_def, charPolyExt_of_not_hasAmbientHyperplane hA,
          charPolyAffine_eq_castSucc_of_degenerate A hdeg,
          ← charPolyExt_of_not_hasAmbientHyperplane hA', ← whitneyFirstUnsigned_def,
          card_affineNBCSet_eq_castSucc_of_degenerate A hA hdeg k]
        exact affine_nbc_fin_aux m V (A ∘ Fin.castSucc) k hk
      · push Not at hdeg
        obtain ⟨h_lin, h_uniq⟩ := hdeg
        classical
        have _ : Fintype {j : Fin (m + 1) //
            ¬ (flatOfHyperplane A (Fin.last m) h_lin).set ⊆ affineHyperplaneSet (A j)} :=
          Subtype.fintype _
        rw [card_affineNBCSet_eq_add_restrict A hA h_lin h_uniq k]
        have hA' : ¬ hasAmbientHyperplane (A ∘ Fin.castSucc) := fun h ↦
          hA (by
            obtain ⟨i, hi⟩ := (hasAmbientHyperplane_def _).mp h
            exact (hasAmbientHyperplane_def A).mpr ⟨i.castSucc, hi⟩)
        let Hfl := flatOfHyperplane A (Fin.last m) h_lin
        have hdim : finrank F (dirSubspace Hfl) + 1 = finrank F V :=
          finrank_dirSubspace_flatOfHyperplane A (Fin.last m) h_lin
        have hih1 := affine_nbc_fin_aux m V (A ∘ Fin.castSucc) k hk
        cases k with
        | zero =>
          simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, add_zero]
          rw [← hih1, whitneyFirstUnsigned_def, whitneyFirstUnsigned_def,
            charPolyExt_of_not_hasAmbientHyperplane hA,
            charPolyExt_of_not_hasAmbientHyperplane hA',
            charPolyAffine_eq_sub_restrict A h_lin h_uniq, Polynomial.coeff_sub]
          have h0 : (charPolyAffine (arrRestrict A Hfl)).coeff (finrank F V - 0) = 0 :=
            coeff_charPolyAffine_eq_zero_of_lt _ (by omega)
          rw [h0, sub_zero]
        | succ k' =>
          have hlt :
              finrank F ↥(dirSubspace (flatOfHyperplane A (Fin.last m) h_lin)) < finrank F V := by
            dsimp only [Hfl] at hdim; omega
          let e_ord := @orderIsoSubtypeFin
            {j : Fin (m + 1) // ¬ Hfl.set ⊆ affineHyperplaneSet (A j)} _ _
          have hord_eq : (affineNBCSet (arrRestrict A Hfl ∘ e_ord) inferInstance k').card =
              (affineNBCSet (arrRestrict A Hfl) inferInstance k').card :=
            card_affineNBCSet_congr_orderIso e_ord (fun _ ↦ rfl) k'
          have hih2' := affine_nbc_fin_aux _ (dirSubspace Hfl)
            (arrRestrict A Hfl ∘ e_ord) k' (by omega)
          have hcomp : charPolyAffine (arrRestrict A Hfl ∘ e_ord) =
              charPolyAffine (arrRestrict A Hfl) :=
            charPolyAffine_of_affineEquiv (LinearEquiv.refl F _) e_ord.toEquiv 0 (fun _ ↦ by simp)
          have hnot_res : ¬ hasAmbientHyperplane (arrRestrict A Hfl ∘ e_ord) := fun h ↦
            not_hasAmbientHyperplane_arrRestrict A Hfl (by
              obtain ⟨i, hi⟩ := (hasAmbientHyperplane_def _).mp h
              exact (hasAmbientHyperplane_def _).mpr ⟨e_ord i, hi⟩)
          rw [hord_eq, whitneyFirstUnsigned_def,
            charPolyExt_of_not_hasAmbientHyperplane hnot_res, hcomp] at hih2'
          have hsub : finrank F V - (k' + 1) = finrank F (dirSubspace Hfl) - k' := by omega
          have h1_alt := neg_one_pow_mul_coeff_charPolyAffine (A ∘ Fin.castSucc) hk
          have h2_alt := neg_one_pow_mul_coeff_charPolyAffine (arrRestrict A Hfl)
            (by omega : k' ≤ finrank F (dirSubspace Hfl))
          have h_alt := neg_one_pow_mul_coeff_charPolyAffine A hk
          rw [charPolyAffine_eq_sub_restrict A h_lin h_uniq, Polynomial.coeff_sub, mul_sub] at h_alt
          have hpow : (-1 : ℤ) ^ (k' + 1) = -((-1 : ℤ) ^ k') := by rw [pow_succ', neg_one_mul]
          rw [hpow, neg_mul] at h1_alt h_alt
          have hnat : ((charPolyAffine A).coeff (finrank F V - (k' + 1))).natAbs =
              ((charPolyAffine (A ∘ Fin.castSucc)).coeff (finrank F V - (k' + 1))).natAbs +
                ((charPolyAffine (arrRestrict A Hfl)).coeff
                  (finrank F (dirSubspace Hfl) - k')).natAbs := by
            rw [charPolyAffine_eq_sub_restrict A h_lin h_uniq, Polynomial.coeff_sub]
            rw [hsub] at h1_alt h_alt ⊢
            dsimp only [Hfl] at h1_alt h2_alt h_alt ⊢
            zify at h1_alt h2_alt h_alt ⊢
            linarith
          simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right]
          rw [← hih1, ← hih2', whitneyFirstUnsigned_def, whitneyFirstUnsigned_def,
            charPolyExt_of_not_hasAmbientHyperplane hA,
            charPolyExt_of_not_hasAmbientHyperplane hA', hnat]
termination_by m V _ _ _ _ _ _ => (finrank F V, m)
decreasing_by all_goals simp_wf; omega

/-- **Theorem 4.1 (Affine NBC Theorem)**: for any hyperplane arrangement
`A` in a `d`-dimensional vector space `V` and any total order `ord` on `ι`, the unsigned Whitney
number of the first kind equals the number of affine NBC `k`-subsets: `w_k^+(A) = #NBC_k(A)`
for all `0 ≤ k ≤ d`. -/
theorem affine_nbc_theorem [Fintype ι] [Module.Finite F V]
    (A : ι → (V →ₗ[F] F) × F) (ord : LinearOrder ι) {k : ℕ} (hk : k ≤ finrank F V) :
    whitneyFirstUnsigned A k = (affineNBCSet A ord k).card := by
  let e := orderIsoUnivOfLinearOrder ord
  have hcard_eq : (affineNBCSet (A ∘ e) inferInstance k).card = (affineNBCSet A ord k).card :=
    card_affineNBCSet_congr_orderIso e (fun _ ↦ rfl) k
  have hwhitney_eq : whitneyFirstUnsigned (A ∘ e) k = whitneyFirstUnsigned A k :=
    whitneyFirstUnsigned_of_affineEquiv_set (LinearEquiv.refl F V) e.toEquiv 0
      (fun _ ↦ Iff.rfl) (fun _ _ ↦ by simp) k
  rw [← hwhitney_eq, ← hcard_eq]
  exact affine_nbc_fin_aux (Fintype.card ι) V (A ∘ e) k hk

/-- **Equation `\eqref{NBC-Theorem}`**: when `V ∉ A` and `j ≤ i`,
`c_{ij}(A) = ∑_{X ∈ L(A), dim X = i} #NBC_j(A / X)`. -/
theorem whitneyCoeff_eq_sum_card_affineNBCSet [Fintype ι] [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} (hA : ¬ hasAmbientHyperplane A) {i j : ℕ} (hji : j ≤ i)
    [∀ X : AffineFlat A, Fintype {r : ι // ¬ X.set ⊆ affineHyperplaneSet (A r)}]
    (ordX : ∀ X : AffineFlat A, LinearOrder {r : ι // ¬ X.set ⊆ affineHyperplaneSet (A r)}) :
    whitneyCoeff A i j =
      (Finset.univ.filter fun X : AffineFlat A ↦ affineFlatDim X = i).sum fun X ↦
        (affineNBCSet (arrRestrict A X) (ordX X) j).card := by
  classical
  rw [whitneyCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
  refine Finset.sum_congr rfl fun X hXm ↦ ?_
  have hjX : j ≤ finrank F (dirSubspace X) := by
    rw [finrank_dirSubspace_eq, (Finset.mem_filter.mp hXm).2]; exact hji
  convert affine_nbc_theorem (arrRestrict A X) (ordX X) hjX

end AffineNBC

end Papers.arxiv_2308_09885
