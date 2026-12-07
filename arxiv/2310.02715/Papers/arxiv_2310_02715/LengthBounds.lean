module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v2), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2310_02715.AsymptoticThresholds
public import Papers.arxiv_2310_02715.ConcatenationLift

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Upper Bounds on Saturating Sets and the Covering Length Function

This module formalizes the main asymptotic length and saturating-set bounds from Section 1,
Subsection 3.2, and Section 4 of Davydov, Marcugini, and Pambianco (`arXiv:2310.02715v2`) under
standard Lean axioms:

1. **Completion general position, AMDS/MDS dichotomy, and coplanar step-1 refinement**:
   * `inGeneralPosition_completionSet_of_ncard_le_one`: adjoining at most `1` uncovered point to an
     `R`-general-position set of size `≥ R` preserves `R`-general position.
   * `not_forall_isRhoCovered_sub_two_of_choose_mul_lt`: point-counting obstruction to
     `(R - 2)`-covering of `PG F R`.
   * `constructionB_completion_code_amds_or_mds`: every greedy `ConstructionBTrace` leaving at most
     `1` uncovered point under the `(R - 2)`-obstruction yields an `[n, n - (R + 1)]_F R` covering
     code of minimum distance `d ∈ {R + 1, R + 2}` that is either AMDS or MDS.
   * `exists_amds_constructionBTrace`: refining sub-step `i = 2` at step `1` to place `A₂` inside
     `subspaceV K₀ ⊓ H` guarantees `R + 1` coplanar points while preserving every greedy average
     gain inequality, forcing `¬ InGeneralPosition (R + 1)` and hence exact AMDS codes
     (`d = R + 1`).
2. **Single-block saturating and covering bounds (`r = R + 1`)**:
   * `eventually_exists_amds_saturating_and_coveringCode`,
     `qMinSaturatingSize_and_qLengthFun_single_bound`, `cNew_isEquivalent_one_div_exp`,
     `mul_cNew_isEquivalent_div_exp`.
3. **Lifted multi-block family and headline asymptotic upper bounds (`r = t * R + 1`)**:
   * `repairedRemainder`, `repairedRemainder_isLittleO`,
     `eventually_exists_coveringCode_family_tR_add_one`, `qLengthFun_tR_add_one_asymptotic_bound`,
     and the concrete `ZMod 7` (`R = 3`, `w = 1`) witness `nonvacuity_amds_trace_zmod7`.

## Main declarations

* `Papers.arxiv_2310_02715.inGeneralPosition_completionSet_of_ncard_le_one`,
  `Papers.arxiv_2310_02715.not_forall_isRhoCovered_sub_two_of_choose_mul_lt`,
  `Papers.arxiv_2310_02715.constructionB_completion_code_amds_or_mds`,
  `Papers.arxiv_2310_02715.exists_amds_constructionBTrace`.
* `Papers.arxiv_2310_02715.eventually_exists_amds_saturating_and_coveringCode`,
  `Papers.arxiv_2310_02715.qMinSaturatingSize_and_qLengthFun_single_bound`,
  `Papers.arxiv_2310_02715.cNew_isEquivalent_one_div_exp`,
  `Papers.arxiv_2310_02715.mul_cNew_isEquivalent_div_exp`.
* `Papers.arxiv_2310_02715.repairedRemainder`,
  `Papers.arxiv_2310_02715.repairedRemainder_isLittleO`,
  `Papers.arxiv_2310_02715.eventually_exists_coveringCode_family_tR_add_one`,
  `Papers.arxiv_2310_02715.qLengthFun_tR_add_one_asymptotic_bound`,
  `Papers.arxiv_2310_02715.nonvacuity_amds_trace_zmod7`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v2`):
  * Lines 205–216 (Main Theorem 1.1):
    `eventually_exists_coveringCode_family_tR_add_one`, `qLengthFun_tR_add_one_asymptotic_bound`,
    `cNew_isEquivalent_one_div_exp`, `mul_cNew_isEquivalent_div_exp`.
  * Lines 535, 830–832 (Theorem 3.9, AMDS code property of Construction B):
    `inGeneralPosition_completionSet_of_ncard_le_one`,
    `not_forall_isRhoCovered_sub_two_of_choose_mul_lt`,
    `constructionB_completion_code_amds_or_mds`, `exists_amds_constructionBTrace`.
  * Lines 813–826 (Theorem 3.8): `eventually_exists_amds_saturating_and_coveringCode`,
    `qMinSaturatingSize_and_qLengthFun_single_bound`.
  * Lines 850–865 (Theorem 4.2):
    `repairedRemainder`, `repairedRemainder_isLittleO`,
    `eventually_exists_coveringCode_family_tR_add_one`, `qLengthFun_tR_add_one_asymptotic_bound`.

## Formalization notes

* Each step of Construction B adjoins `R` points, so after `w = optStepCount R q` steps the
  completed point set has cardinality `(w + 1) * R + #U_w ≤ R * cNew R * q^(1 / R) *
  (log q)^(1 / R) + (3 * R + 1)` rather than `cNew R * q^(1 / R) * (log q)^(1 / R) + 1 + R`;
  correspondingly `repairedRemainder R t q` carries `(3 * R + 1) * q^(t - 1)` in Theorem 4.2 and
  Theorem 1.1 while remaining `o(q^((r - R) / R))`.
* An arbitrary greedy Construction B run can land in `(R + 1)`-general position (yielding an MDS
  code with `d = R + 2`, as shown in `Papers/arxiv_2310_02715/Counterexamples.lean`);
  `constructionB_completion_code_amds_or_mds` proves the general `TauCeti.IsAMDS ∨ IsMDS` dichotomy,
  while `exists_amds_constructionBTrace` refines sub-step `i = 2` at step `1`
  (`A₂ ∈ subspaceV K₀ ⊓ H`) to guarantee genuine AMDS codes (`d = R + 1`) achieving the asymptotic
  bound.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

/-! ### 1. Completion general position, saturation, and coplanar step-1 AMDS refinement -/

private lemma independent_of_subset_card_le {F : Type*} [Field F] {N m : ℕ}
    {D U : Finset (PG F N)} (hsub : D ⊆ U) (hcard : D.card ≤ m)
    (hgp : Projectivization.InGeneralPosition m (fun x : U ↦ x.1)) :
    Projectivization.Independent (fun x : D ↦ x.1) :=
  (hgp.comp_injective (h := fun x : D ↦ (⟨x.1, hsub x.2⟩ : U))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → PG F N) h)) Finset.univ
    (by simp [hcard])).comp_injective
    (h := fun x : D ↦ ⟨x, Finset.mem_univ x⟩) (fun _ _ h ↦ Subtype.mk.inj h)

private lemma finrank_subspaceV_eq_of_independent {F : Type*} [Field F] {R : ℕ}
    {D : Finset (PG F R)} (hind : Projectivization.Independent (fun x : D ↦ x.1)) :
    Module.finrank F (subspaceV D).submodule = D.card := by
  rw [subspaceV_def, Projectivization.Subspace.submodule_span_eq_span_rep]
  have himg : Projectivization.rep '' (D : Set (PG F R)) = Set.range (fun x : D ↦ x.1.rep) := by
    ext v; simp
  rw [himg]
  exact (linearIndependent_iff_card_eq_finrank_span.mp
    (Projectivization.independent_iff.mp hind)).symm.trans (Fintype.card_coe D)

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ x ∈ s, f x).ncard ≤ ∑ x ∈ s, (f x).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma theta_succ_eq_mul_add_one (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    theta (m + 1) q = q * theta m q + 1 := by
  induction m with
  | zero => rw [theta_one hq, theta_zero hq]; ring
  | succ m ih =>
    calc
      theta (m + 1 + 1) q = theta (m + 1) q + q ^ (m + 1 + 1) := theta_succ (m + 1) hq
      _ = q * theta m q + 1 + q * q ^ (m + 1) := by rw [ih, pow_succ']
      _ = q * (theta m q + q ^ (m + 1)) + 1 := by ring
      _ = q * theta (m + 1) q + 1 := by rw [theta_succ m hq]

/-- Adjoining at most one `(R - 1)`-uncovered point to a finite `R`-general-position set `K` of
cardinality at least `R` in `PG F R` (`2 ≤ R`) preserves `R`-general position on
`completionSet K`. -/
theorem inGeneralPosition_completionSet_of_ncard_le_one {F : Type*} [Field F] [Finite F]
    {R : ℕ} (hR : 2 ≤ R) {K : Finset (PG F R)} (hK_card : R ≤ K.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K ↦ x.1))
    (hunc : (uncoveredSet (K : Set (PG F R))).ncard ≤ 1) :
    Projectivization.InGeneralPosition R (fun x : completionSet K ↦ x.1) := by
  classical
  have hcomp_coe : (completionSet K : Set (PG F R)) =
      (K : Set (PG F R)) ∪ uncoveredSet (K : Set (PG F R)) := by
    rw [completionSet_def, Finset.coe_union, Set.Finite.coe_toFinset]
  have hsubsing : (uncoveredSet (K : Set (PG F R))).Subsingleton :=
    (Set.ncard_le_one_iff_eq (s := uncoveredSet (K : Set (PG F R))) (hs := Set.toFinite _)).mp hunc
      |>.elim (fun h _ hx _ hy ↦ False.elim (by rw [h] at hx; exact hx))
        (fun ⟨a, ha⟩ x hx y hy ↦ by rw [ha] at hx hy; rw [hx, hy])
  by_cases hemp : uncoveredSet (K : Set (PG F R)) = ∅
  · have hsub : completionSet K ⊆ K := fun x hx ↦ by
      have hx' : x ∈ (K : Set (PG F R)) ∪ uncoveredSet (K : Set (PG F R)) :=
        hcomp_coe ▸ Finset.mem_coe.mpr hx
      simpa [hemp] using hx'
    intro s hs
    let embK : completionSet K ↪ K :=
      ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → PG F R) h)⟩
    exact (hgp (s.map embK) (by simpa using hs)).comp_injective
      (h := fun y : s ↦ (⟨embK y.1, Finset.mem_map_of_mem embK y.2⟩ : s.map embK))
      (fun x y h ↦ Subtype.ext (embK.injective (congrArg (Subtype.val : s.map embK → K) h)))
  · obtain ⟨P₀, hP₀_unc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hsing : uncoveredSet (K : Set (PG F R)) = {P₀} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hP₀_unc, fun y hy ↦ hsubsing hy hP₀_unc⟩
    obtain ⟨hP₀_notK, hP₀_notCov⟩ := mem_uncoveredSet_iff.mp hP₀_unc
    have heq : completionSet K = insert P₀ K := Finset.coe_inj.mp (by
      rw [hcomp_coe, hsing, Finset.coe_insert, Set.union_singleton])
    intro s hs
    let emb : (completionSet K) ↪ PG F R := ⟨Subtype.val, Subtype.val_injective⟩
    let E : Finset (PG F R) := s.map emb
    have hE_card : E.card ≤ R := by simpa [E] using hs
    have hE_sub : E ⊆ insert P₀ K := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact heq ▸ y.2
    suffices hindE : Projectivization.Independent (fun x : E ↦ x.1) by
      exact hindE.comp_injective
        (h := fun y : s ↦ (⟨emb y.1, Finset.mem_map_of_mem emb y.2⟩ : E))
        (fun x₁ x₂ h ↦ Subtype.ext (emb.injective (congrArg (Subtype.val : E → PG F R) h)))
    by_cases hP₀E : P₀ ∈ E
    · let D : Finset (PG F R) := E.erase P₀
      have hDK : D ⊆ K := fun x hx ↦
        (Finset.mem_insert.mp (hE_sub (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
      have hD_card : D.card ≤ R - 1 := by rw [Finset.card_erase_of_mem hP₀E]; omega
      obtain ⟨D', hDD', hD'K, hD'_card⟩ :=
        Finset.exists_subsuperset_card_eq hDK (by omega : D.card ≤ R) hK_card
      have hindD' := independent_of_subset_card_le hD'K hD'_card.le hgp
      have hindD := independent_of_subset_card_le hDK (by omega) hgp
      have hP₀_not_span : P₀ ∉ Projectivization.Subspace.span (D : Set (PG F R)) := fun hmem ↦
        hP₀_notCov <| isRhoCovered_iff.mpr ⟨D', Finset.coe_subset.mpr hD'K, by omega, hindD',
          Projectivization.Subspace.span_le_span (Finset.coe_subset.mpr hDD') hmem⟩
      have hP₀D : P₀ ∉ (D : Set (PG F R)) := fun hm ↦
        hP₀_not_span (Projectivization.Subspace.subset_span (D : Set (PG F R)) hm)
      have hrep_not : P₀.rep ∉ Submodule.span F (Projectivization.rep '' (D : Set (PG F R))) := by
        intro hmem; apply hP₀_not_span
        rw [← Projectivization.Subspace.submodule_span_eq_span_rep] at hmem
        have := (Projectivization.Subspace.mem_submodule_iff _ P₀.rep_ne_zero).mp hmem
        rwa [P₀.mk_rep] at this
      have hli : LinearIndepOn F Projectivization.rep (E : Set (PG F R)) := by
        have hE_eq : E = insert P₀ D := (Finset.insert_erase hP₀E).symm
        rw [hE_eq, Finset.coe_insert]
        exact (linearIndepOn_insert hP₀D).mpr ⟨Projectivization.independent_iff.mp hindD, hrep_not⟩
      exact Projectivization.independent_iff.mpr hli
    · exact independent_of_subset_card_le
        (fun x hx ↦ (Finset.mem_insert.mp (hE_sub hx)).resolve_left (fun hEq ↦ hP₀E (hEq ▸ hx)))
        hE_card hgp

/-- Point-counting obstruction to `(R - 2)`-covering of `PG F R` (`2 ≤ R`): if
`Nat.choose S.card (R - 1) * theta (R - 2) (Fintype.card F) < theta R (Fintype.card F)`, then `S`
cannot `(R - 2)`-cover every point of `PG F R`. -/
theorem not_forall_isRhoCovered_sub_two_of_choose_mul_lt {F : Type*} [Field F] [Fintype F]
    {R : ℕ} (hR : 2 ≤ R) {S : Finset (PG F R)}
    (hlt : Nat.choose S.card (R - 1) * theta (R - 2) (Fintype.card F) <
      theta R (Fintype.card F)) :
    ¬ ∀ P : PG F R, IsRhoCovered (S : Set (PG F R)) (R - 2) P := by
  classical
  intro hcov
  let B : Finset (Finset (PG F R)) :=
    (S.powersetCard (R - 1)).filter fun D ↦ Projectivization.Independent (fun x : D ↦ x.1)
  have huniv : (Set.univ : Set (PG F R)) ⊆ ⋃ D ∈ B, (subspaceV D : Set (PG F R)) := fun P _ ↦ by
    obtain ⟨D, hDS, hD_card, hind, hmem⟩ := isRhoCovered_iff.mp (hcov P)
    have hD_mem : D ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.coe_subset.mp hDS, by omega⟩, hind⟩
    exact Set.mem_biUnion hD_mem (by rw [subspaceV_def]; exact hmem)
  have hncard_D : ∀ D ∈ B, (subspaceV D : Set (PG F R)).ncard = theta (R - 2) (Fintype.card F) := by
    intro D hD
    obtain ⟨hD_pow, hind⟩ := Finset.mem_filter.mp hD
    have hcard := (Finset.mem_powersetCard.mp hD_pow).2
    exact ncard_subspace_eq_theta (by rw [finrank_subspaceV_eq_of_independent hind, hcard]; omega)
  have hB_card : B.card ≤ Nat.choose S.card (R - 1) :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard _ _)
  have hle : theta R (Fintype.card F) ≤
      Nat.choose S.card (R - 1) * theta (R - 2) (Fintype.card F) := by
    calc
      theta R (Fintype.card F) = (Set.univ : Set (PG F R)).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_PG_eq_theta]
      _ ≤ (⋃ D ∈ B, (subspaceV D : Set (PG F R))).ncard :=
        Set.ncard_le_ncard huniv (Set.toFinite _)
      _ ≤ ∑ D ∈ B, (subspaceV D : Set (PG F R)).ncard := ncard_biUnion_finset_le _ _
      _ = B.card * theta (R - 2) (Fintype.card F) := by
        rw [Finset.sum_congr rfl hncard_D, Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.choose S.card (R - 1) * theta (R - 2) (Fintype.card F) :=
        Nat.mul_le_mul_right _ hB_card
  omega

/-- For any `ConstructionBTrace` (`3 ≤ R`) whose final uncovered set has cardinality at most `1`
and whose completed point set `S = completionSet (T.K (Fin.last w))` satisfies the `(R - 2)`
point-count bound, `S` is `(R - 1)`-saturating and in `R`-general position, and `codeOfPointSet e`
is an `[n, n - (R + 1)]_F R` covering code of minimum distance `d ∈ {R + 1, R + 2}` that is either
almost MDS or MDS (and is almost MDS iff `S` fails `(R + 1)`-general position). -/
theorem constructionB_completion_code_amds_or_mds {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {R w n : ℕ} (hR : 3 ≤ R) (T : ConstructionBTrace F R w)
    (e : Fin n ≃ completionSet (T.K (Fin.last w)))
    (hunc : (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ 1)
    (hchoose : Nat.choose (completionSet (T.K (Fin.last w))).card (R - 1) *
        theta (R - 2) (Fintype.card F) < theta R (Fintype.card F)) :
    let S := completionSet (T.K (Fin.last w))
    IsSaturatingSet (S : Set (PG F R)) (R - 1) ∧
      Projectivization.InGeneralPosition R (fun x : S ↦ x.1) ∧
      IsCoveringCode (codeOfPointSet e) (R + 1) R ∧
      (R + 1 ≤ (codeOfPointSet e : Set (Fin n → F)).hammingMinDist ∧
        (codeOfPointSet e : Set (Fin n → F)).hammingMinDist ≤ R + 2) ∧
      (TauCeti.IsAMDS (codeOfPointSet e) ∨ TauCeti.IsMDS (codeOfPointSet e)) ∧
      (TauCeti.IsAMDS (codeOfPointSet e) ↔
        ¬ Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1)) := by
  dsimp only
  have hnot_sub2 := not_forall_isRhoCovered_sub_two_of_choose_mul_lt (by omega) hchoose
  have hind0 := independent_of_subset_card_le Finset.Subset.rfl T.card_zero.le T.gp_zero
  have hsat : IsSaturatingSet (completionSet (T.K (Fin.last w)) : Set (PG F R)) (R - 1) :=
    isSaturatingSet_completionSet_of_not_sub_two (by omega) (T.K_zero_subset (Fin.last w))
      T.card_zero hind0 hnot_sub2
  have hK_card : R ≤ (T.K (Fin.last w)).card := by
    rw [T.card_K (by omega) (Fin.last w), Fin.val_last]
    exact Nat.le_mul_of_pos_left R (by omega)
  have hgp : Projectivization.InGeneralPosition R
      (fun x : completionSet (T.K (Fin.last w)) ↦ x.1) :=
    inGeneralPosition_completionSet_of_ncard_le_one (by omega) hK_card
      (T.inGeneralPosition_K (by omega) (Fin.last w)) hunc
  have hcov : IsCoveringCode (codeOfPointSet e) (R + 1) R :=
    (isSaturatingSet_iff_isCoveringCode_codeOfPointSet e (by omega) (by omega)).mp hsat
  have hdist := hammingMinDist_codeOfPointSet_bounds e (by omega) hsat hgp
  have hamds := isAMDS_codeOfPointSet_iff e (by omega) hsat hgp
  have hmds := isMDS_codeOfPointSet_iff e (by omega) hsat
  have hor : TauCeti.IsAMDS (codeOfPointSet e) ∨ TauCeti.IsMDS (codeOfPointSet e) := by
    by_cases hgp1 : Projectivization.InGeneralPosition (R + 1)
        (fun x : completionSet (T.K (Fin.last w)) ↦ x.1)
    · exact Or.inr (hmds.mpr hgp1)
    · exact Or.inl (hamds.mpr hgp1)
  exact ⟨hsat, hgp, hcov, hdist, hor, hamds⟩

private lemma stepPrefix_update_preserve {F : Type*} [Field F] {R m : ℕ}
    (P₀ : Fin R → PG F R) (n : Fin R) (Q : PG F R) (hm : m ≤ n.1) :
    stepPrefix (Function.update P₀ n Q) m = stepPrefix P₀ m := by
  classical
  rw [stepPrefix_def, stepPrefix_def]
  refine Finset.image_congr fun j hj ↦ ?_
  have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
  simp [Function.update, show j ≠ n from fun heq ↦ absurd (congrArg Fin.val heq) (by omega)]

private lemma exists_stepPts_extending_pair {F : Type*} [Field F] [Fintype F] {R : ℕ}
    (hR : 3 ≤ R) {H : PGSubspace F R} {K₀ : Finset (PG F R)} {A₁ A₂ : PG F R}
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K₀ : Set (PG F R)))
    (hK₀_card : K₀.card = R) (hgp : Projectivization.InGeneralPosition R (fun x : K₀ ↦ x.1))
    (hA₁ : A₁ ∈ candidateSet H K₀ ∅) (hA₂ : A₂ ∈ candidateSet H K₀ {A₁})
    (hsuff : (bCount R 1 R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1)) :
    ∃ P_step : Fin R → PG F R,
      P_step ⟨0, by omega⟩ = A₁ ∧ P_step ⟨1, by omega⟩ = A₂ ∧
      ∀ k : Fin R, P_step k ∈ candidateSet H K₀ (stepPrefix P_step k.1) := by
  classical
  suffices h : ∀ n : ℕ, 2 ≤ n → n ≤ R → ∃ P_step : Fin R → PG F R,
      P_step ⟨0, by omega⟩ = A₁ ∧ P_step ⟨1, by omega⟩ = A₂ ∧
      ∀ k : Fin R, k.1 < n → P_step k ∈ candidateSet H K₀ (stepPrefix P_step k.1) by
    obtain ⟨P_step, h0, h1, hall⟩ := h R (by omega) le_rfl
    exact ⟨P_step, h0, h1, fun k ↦ hall k k.2⟩
  intro n hn₂ hnR
  induction n, hn₂ using Nat.le_induction with
  | base =>
    let P₀ : Fin R → PG F R := fun k ↦ if k.1 = 0 then A₁ else A₂
    refine ⟨P₀, by simp [P₀], by simp [P₀], fun k hk ↦ ?_⟩
    rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
    · rw [hk0, stepPrefix_zero, show k = ⟨0, by omega⟩ from Fin.ext hk0]
      simpa [P₀] using hA₁
    · have hpref1 : stepPrefix P₀ 1 = {A₁} := by
        rw [stepPrefix_def]; ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, hxj⟩
          have hj0 : j.1 = 0 := by omega
          have hP₀j : P₀ j = A₁ := by simp [P₀, hj0]
          exact hxj.symm.trans hP₀j
        · rintro rfl
          exact ⟨⟨0, by omega⟩, by simp, by simp [P₀]⟩
      rw [hk1, hpref1, show k = ⟨1, by omega⟩ from Fin.ext hk1]
      simpa [P₀] using hA₂
  | succ m hm₂ ih =>
    obtain ⟨P₀, h0, h1, hall⟩ := ih (by omega)
    have hm_lt : m < R := by omega
    obtain ⟨hsub_cand, hcard_m, _, hgp_m⟩ :=
      stepPrefix_properties (by omega) (by omega : R - 1 ≤ K₀.card) hdisj hgp hm_lt.le hall
    have hP_H : (stepPrefix P₀ m : Set (PG F R)) ⊆ (H : Set (PG F R)) := fun _ hx ↦
      (mem_candidateSet_iff.mp (hsub_cand hx)).1
    have hK₀_mul : K₀.card = 1 * R := by simpa using hK₀_card
    have hne_cand : (candidateSet H K₀ (stepPrefix P₀ m)).Nonempty := by
      by_cases htop : m + 1 = R
      · exact candidateSet_nonempty_top_of_lt hR hH hdisj hP_H hK₀_mul
          (by rw [hcard_m]; omega) hgp_m hsuff
      · have hq_pos : (0 : ℝ) < Fintype.card F :=
          Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) Fintype.one_lt_card)
        have hbR : (bCount R 1 (m + 1) : ℝ) ≤ (bCount R 1 R : ℝ) := by
          exact_mod_cast bCount_mono (by omega)
        exact candidateSet_nonempty_of_lt_of_le_sub_one hR le_rfl (i := m + 1) (by omega)
          (by omega) hH hdisj hP_H hK₀_mul (by rw [hcard_m]; omega) hgp_m (by linarith)
    obtain ⟨Q, hQ⟩ := hne_cand
    have hne0 : (⟨0, by omega⟩ : Fin R) ≠ ⟨m, hm_lt⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    have hne1 : (⟨1, by omega⟩ : Fin R) ≠ ⟨m, hm_lt⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    refine ⟨Function.update P₀ ⟨m, hm_lt⟩ Q, ?_, ?_, fun k hk ↦ ?_⟩
    · rw [Function.update_of_ne hne0]; exact h0
    · rw [Function.update_of_ne hne1]; exact h1
    · rw [stepPrefix_update_preserve P₀ ⟨m, hm_lt⟩ Q (by omega : k.1 ≤ m)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · rw [Function.update_of_ne (fun hEq ↦ hlt.ne (congrArg Fin.val hEq))]
        exact hall k hlt
      · rw [show k = ⟨m, hm_lt⟩ from Fin.ext heq, Function.update_self]; exact hQ

/-- Coplanar sub-step refinement of `ConstructionBTrace` (`3 ≤ R`, `1 ≤ w`): when
`bCount R 1 2 ≤ Fintype.card F` together with the skew-hyperplane and step-`w` candidate bounds,
choosing `A₂` inside `subspaceV K₀ ⊓ H` at step `1` produces a `w`-step trace starting from `K₀`
that satisfies the greedy leading-point average gain inequality at every step and forces both
`T.K (Fin.last w)` and `completionSet (T.K (Fin.last w))` to fail `(R + 1)`-general position. -/
theorem exists_amds_constructionBTrace {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (hw : 1 ≤ w) {K₀ : Finset (PG F R)}
    (hK₀_card : K₀.card = R) (hK₀_gp : Projectivization.InGeneralPosition R (fun x : K₀ ↦ x.1))
    (hb12 : bCount R 1 2 ≤ Fintype.card F) (hskew : w * R < Fintype.card F + 1)
    (hsuff : (bCount R w R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1)) :
    ∃ T : ConstructionBTrace F R w,
      T.K 0 = K₀ ∧
      (∀ m : Fin w,
        (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
            ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
          (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R))
            (T.stepPts m ⟨0, by omega⟩) : ℝ)) ∧
      ¬ Projectivization.InGeneralPosition (R + 1) (fun x : T.K (Fin.last w) ↦ x.1) ∧
      ¬ Projectivization.InGeneralPosition (R + 1)
          (fun x : completionSet (T.K (Fin.last w)) ↦ x.1) := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hind₀ := independent_of_subset_card_le Finset.Subset.rfl hK₀_card.le hK₀_gp
  have hhyp₀ : IsProjectiveHyperplane (subspaceV K₀) := by
    rw [isProjectiveHyperplane_iff, finrank_subspaceV_eq_of_independent hind₀, hK₀_card]
  suffices hind_w : ∀ m : ℕ, 1 ≤ m → m * R < Fintype.card F + 1 →
      (bCount R m R : ℝ) + (Fintype.card F : ℝ) <
        ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) →
      ∃ T : ConstructionBTrace F R m,
        T.K 0 = K₀ ∧
        (∀ j : Fin m,
          (sumDelta (T.hyp j) (T.K j.castSucc) : ℝ) /
              ((candidateSet (T.hyp j) (T.K j.castSucc) ∅).ncard : ℝ) ≤
            (deltaCount (T.hyp j) (T.K j.castSucc : Set (PG F R))
              (T.stepPts j ⟨0, by omega⟩) : ℝ)) ∧
        ∃ E : Finset (PG F R), E ⊆ T.K (Fin.last m) ∧ E.card = R + 1 ∧
          (E : Set (PG F R)) ⊆ (subspaceV K₀ : Set (PG F R)) by
    obtain ⟨T, hT0, hTavg, E, hET, hE_card, hEV₀⟩ := hind_w w hw hskew hsuff
    have hE_comp : E ⊆ completionSet (T.K (Fin.last w)) :=
      hET.trans (by rw [completionSet_def]; exact Finset.subset_union_left)
    exact ⟨T, hT0, hTavg,
      not_inGeneralPosition_succ_of_hyperplane_subset hhyp₀ hET hEV₀ hE_card,
      not_inGeneralPosition_succ_of_hyperplane_subset hhyp₀ hE_comp hEV₀ hE_card⟩
  intro m hm
  refine Nat.le_induction ?_ ?_ m hm
  · intro hskew1 hsuff1
    have hK₀_lt : K₀.card < Fintype.card F + 1 := by simpa [hK₀_card] using hskew1
    obtain ⟨H, hH, hdisj⟩ := exists_hyperplane_disjoint (by omega) hK₀_lt
    have hb11 : bCount R 1 1 ≤ Fintype.card F + 1 :=
      (bCount_mono (by omega)).trans (hb12.trans (Nat.le_succ _))
    have hgpU₀ : Projectivization.InGeneralPosition R
        (fun x : (K₀ ∪ ∅ : Finset (PG F R)) ↦ x.1) := by
      rw [Finset.union_empty]; exact hK₀_gp
    have hK₀_mul : K₀.card = 1 * R := by simpa using hK₀_card
    obtain ⟨A₁, hA₁, _, hA₁_avg⟩ := exists_leading_point_ge_avg <|
      candidateSet_nonempty_of_bCount_le_card_add_one hR le_rfl le_rfl (by omega) hH hdisj
        (by simp) hK₀_mul (by simp) hgpU₀ hb11
    have hne_hyp : subspaceV K₀ ≠ H := fun heq ↦ by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < K₀.card)
      have hx₀V : x₀ ∈ (subspaceV K₀ : Set (PG F R)) := by
        rw [SetLike.mem_coe, subspaceV_def]
        exact Projectivization.Subspace.subset_span (K₀ : Set (PG F R)) hx₀
      exact Set.disjoint_left.mp hdisj (heq ▸ hx₀V) hx₀
    have hncard_inf := ncard_inf_of_isProjectiveHyperplane_ne (by omega) hhyp₀ hH hne_hyp
    have hA₁H : ({A₁} : Set (PG F R)) ⊆ (H : Set (PG F R)) := by
      simpa using (mem_candidateSet_iff.mp hA₁).1
    have hgp_A₁ : Projectivization.InGeneralPosition R
        (fun x : (K₀ ∪ {A₁} : Finset (PG F R)) ↦ x.1) := by
      simpa using inGeneralPosition_union_insert_of_mem_candidateSet (by omega)
        (by rw [Finset.union_empty, hK₀_card]; omega) hgpU₀ hA₁
    obtain ⟨_, hforb_hi⟩ := ncard_forbiddenUnion_bounds_of_le_sub_one hR le_rfl (i := 2)
      (by omega) (by omega) hH hdisj (by simpa using hA₁H) hK₀_mul (by simp) hgp_A₁
    have hforb_lt : (forbiddenUnion H K₀ {A₁}).ncard <
        ((subspaceV K₀ ⊓ H : PGSubspace F R) : Set (PG F R)).ncard := by
      rw [hncard_inf, show R - 2 = (R - 3) + 1 by omega, theta_succ_eq_mul_add_one (R - 3) hq2]
      have hmul_le := Nat.mul_le_mul_right (theta (R - 3) (Fintype.card F)) hb12
      omega
    have hdiff_ne : (((subspaceV K₀ ⊓ H : PGSubspace F R) : Set (PG F R)) \
        forbiddenUnion H K₀ {A₁}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hsub := Set.sdiff_eq_empty.mp hemp
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    obtain ⟨A₂, hA₂_inf, hA₂_not_forb⟩ := hdiff_ne
    have hA₂V₀ : A₂ ∈ (subspaceV K₀ : Set (PG F R)) := hA₂_inf.1
    have hA₂H : A₂ ∈ (H : Set (PG F R)) := hA₂_inf.2
    have hA₂_cand : A₂ ∈ candidateSet H K₀ {A₁} := mem_candidateSet_iff.mpr ⟨hA₂H, hA₂_not_forb⟩
    obtain ⟨P_step, hP0, hP1, hP_mem⟩ :=
      exists_stepPts_extending_pair hR hH hdisj hK₀_card hK₀_gp hA₁ hA₂_cand hsuff1
    let T₀ : ConstructionBTrace F R 0 :=
      ConstructionBTrace.mk (fun _ ↦ K₀) (fun j ↦ j.elim0) (fun j ↦ j.elim0) hK₀_card hK₀_gp
        (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    let T₁ : ConstructionBTrace F R 1 := T₀.snoc H P_step hH hdisj hP_mem
    have hA₂_notK₀ : A₂ ∉ K₀ := fun hm ↦ Set.disjoint_left.mp hdisj hA₂H hm
    let E : Finset (PG F R) := insert A₂ K₀
    have hET₁ : E ⊆ T₁.K (Fin.last 1) := by
      intro x hx
      have hlast : T₁.K (Fin.last 1) = K₀ ∪ Finset.univ.image P_step := by
        simpa [T₁, T₀] using T₀.snoc_K_last H P_step hH hdisj hP_mem
      rw [hlast]
      rcases Finset.mem_insert.mp hx with rfl | hxK₀
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, hP1⟩)
      · exact Finset.mem_union_left _ hxK₀
    have hE_card : E.card = R + 1 := by rw [Finset.card_insert_of_notMem hA₂_notK₀, hK₀_card]
    have hEV₀ : (E : Set (PG F R)) ⊆ (subspaceV K₀ : Set (PG F R)) := fun x hx ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxK₀
      · exact hA₂V₀
      · rw [SetLike.mem_coe, subspaceV_def]
        exact Projectivization.Subspace.subset_span (K₀ : Set (PG F R)) hxK₀
    have hT₁0 : T₁.K 0 = K₀ := by
      simp [T₁, T₀]
    refine ⟨T₁, hT₁0, fun j ↦ ?_, E, hET₁, hE_card, hEV₀⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    have hjK : T₁.K (0 : Fin 1).castSucc = K₀ := by
      simp [T₁, T₀]
    have hjH : T₁.hyp 0 = H := by
      simpa [T₁] using T₀.snoc_hyp_last H P_step hH hdisj hP_mem
    have hjP : T₁.stepPts 0 = P_step := by
      simpa [T₁] using T₀.snoc_stepPts_last H P_step hH hdisj hP_mem
    rw [hjK, hjH, hjP, hP0]
    exact hA₁_avg
  · intro m hm₁ ih hskew_succ hsuff_succ
    have hm_skew : m * R < Fintype.card F + 1 :=
      lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) hskew_succ.le
    have hb_le : (bCount R m R : ℝ) ≤ (bCount R (m + 1) R : ℝ) := by
      exact_mod_cast bCount_mono (R := R) (w₁ := m) (i₁ := R) (w₂ := m + 1) (i₂ := R)
        (by rw [Nat.succ_mul]; omega)
    obtain ⟨T, hT0, hTavg, E, hET, hE_card, hEV₀⟩ := ih hm_skew (by linarith)
    have hlast_card := T.card_K (by omega) (Fin.last m); rw [Fin.val_last] at hlast_card
    have hlast_gp := T.inGeneralPosition_K (by omega) (Fin.last m)
    obtain ⟨H, hH, hdisj⟩ := exists_hyperplane_disjoint (by omega) (hlast_card ▸ hskew_succ)
    have hgpU : Projectivization.InGeneralPosition R
        (fun x : (T.K (Fin.last m) ∪ ∅ : Finset (PG F R)) ↦ x.1) := by
      rw [Finset.union_empty]; exact hlast_gp
    have hb1_lt : (bCount R (m + 1) 1 : ℝ) <
        ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) := by
      have hb1 : (bCount R (m + 1) 1 : ℝ) ≤ (bCount R (m + 1) R : ℝ) := by
        exact_mod_cast bCount_mono (by omega)
      have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr (by omega)
      linarith
    obtain ⟨A₁, hA₁, _, hA₁_avg⟩ := exists_leading_point_ge_avg <|
      candidateSet_nonempty_of_lt_of_le_sub_one hR (w := m + 1) (i := 1)
        (by omega) le_rfl (by omega) hH hdisj (by simp) hlast_card (by simp) hgpU hb1_lt
    obtain ⟨P_step, hP0, hP_mem⟩ := exists_stepPts_extending_leading hR (w := m + 1) (by omega)
      hH hdisj hlast_card hlast_gp hA₁ hsuff_succ
    let T' := T.snoc H P_step hH hdisj hP_mem
    have hET' : E ⊆ T'.K (Fin.last (m + 1)) := by
      have hlast : T'.K (Fin.last (m + 1)) = T.K (Fin.last m) ∪ Finset.univ.image P_step :=
        T.snoc_K_last H P_step hH hdisj hP_mem
      exact hET.trans (hlast ▸ Finset.subset_union_left)
    have hT'0 : T'.K 0 = K₀ := (T.snoc_K_zero H P_step hH hdisj hP_mem).trans hT0
    refine ⟨T', hT'0, fun j ↦ ?_, E, hET', hE_card, hEV₀⟩
    rw [T.snoc_K_castSucc_eq H P_step hH hdisj hP_mem j]
    by_cases hj : j.1 < m
    · rw [T.snoc_hyp_castSucc_of_lt H P_step hH hdisj hP_mem hj,
        T.snoc_stepPts_castSucc_of_lt H P_step hH hdisj hP_mem hj]
      exact hTavg ⟨j.1, hj⟩
    · have hj_last : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      subst hj_last
      rw [T.snoc_hyp_last, T.snoc_stepPts_last, hP0]
      exact hA₁_avg

/-! ### 2. Single-block asymptotic saturating and length bounds (`r = R + 1`) -/

private lemma eventually_opt_exp_lt_two {R : ℕ} (hR : 3 ≤ R) :
    let k₀ : ℝ := (R.factorial : ℝ) / (R : ℝ) ^ (R - 2)
    ∀ᶠ q : ℕ in Filter.atTop,
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R (stepCount k₀ R q) +
            ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k₀ R q)) +
        ∑ m ∈ Finset.Icc 1 (stepCount k₀ R q),
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
        (R : ℝ) * Real.log q) < 2 := by
  intro k₀
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hk₀_pos : 0 < k₀ := div_pos hfac_pos (pow_pos hR_pos _)
  have hdM := (tendsto_dMinus_sub hk₀_pos hR).const_mul (-((R : ℝ) ^ R / (R.factorial : ℝ)))
  rw [mul_zero] at hdM
  have hdP := (tendsto_dPlus hk₀_pos hR).const_mul (((R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2)
  rw [mul_zero] at hdP
  have hcorr := tendsto_repaired_correction_sum hk₀_pos hR
  have hlog_div : Filter.Tendsto (fun q : ℕ ↦ (R : ℝ) * Real.log q / ((q : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hlog1 : Filter.Tendsto (fun q : ℕ ↦ Real.log (q : ℝ) / (q : ℝ) ^ (1 : ℝ))
        Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h1 := hlog1.const_mul (R : ℝ); rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      exact div_nonneg (mul_nonneg hR_pos.le (Real.log_nonneg hq1)) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      refine (div_le_div_of_nonneg_left (mul_nonneg hR_pos.le (Real.log_nonneg hq1)) hq_pos
        (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)).trans_eq ?_
      rw [Real.rpow_one]; ring
  have htot := ((hdM.add hdP).add hcorr).add hlog_div
  simp only [add_zero] at htot
  have hlt := htot.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [Filter.eventually_ge_atTop 2, hlt] with q hq2 hq_lt
  have hpow_R : (R : ℝ) ^ R = (R : ℝ) ^ (R - 2) * (R : ℝ) ^ 2 := by
    rw [← pow_add, show R - 2 + 2 = R by omega]
  have hprod_k : ((R : ℝ) ^ R / (R.factorial : ℝ)) * k₀ = (R : ℝ) ^ 2 := by
    dsimp [k₀]; rw [hpow_R]; field_simp [hfac_pos.ne', hR_pos.ne']
  have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
  have hid : ((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-dMinus q R (stepCount k₀ R q) +
          ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k₀ R q)) +
      ∑ m ∈ Finset.Icc 1 (stepCount k₀ R q),
        ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
      (R : ℝ) * Real.log q =
    (-((R : ℝ) ^ R / (R.factorial : ℝ))) *
        (dMinus q R (stepCount k₀ R q) - k₀ * (q : ℝ) * Real.log q / ((R : ℝ) * (q + 1))) +
      ((R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 * dPlus q R (stepCount k₀ R q) +
      ∑ m ∈ Finset.Icc 1 (stepCount k₀ R q),
        ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
      (R : ℝ) * Real.log q / ((q : ℝ) + 1) := by
    have hlog_add : (R : ℝ) ^ 2 * ((q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) +
        (R : ℝ) * Real.log q / ((q : ℝ) + 1) = (R : ℝ) * Real.log q := by
      field_simp [hR_pos.ne', hq1_ne]
    calc
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R (stepCount k₀ R q) +
              ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k₀ R q)) +
          ∑ m ∈ Finset.Icc 1 (stepCount k₀ R q),
            ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
              ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
          (R : ℝ) * Real.log q
          = (-((R : ℝ) ^ R / (R.factorial : ℝ))) * dMinus q R (stepCount k₀ R q) +
              ((R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 * dPlus q R (stepCount k₀ R q) +
              ∑ m ∈ Finset.Icc 1 (stepCount k₀ R q),
                ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                  ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
              ((R : ℝ) ^ 2 * ((q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) +
                (R : ℝ) * Real.log q / ((q : ℝ) + 1)) := by rw [hlog_add]; ring
      _ = (-((R : ℝ) ^ R / (R.factorial : ℝ))) *
              (dMinus q R (stepCount k₀ R q) -
                k₀ * (q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) +
            ((R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 * dPlus q R (stepCount k₀ R q) +
            ∑ m ∈ Finset.Icc 1 (stepCount k₀ R q),
              ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
            (R : ℝ) * Real.log q / ((q : ℝ) + 1) := by
          have hk_mul : ((R : ℝ) ^ R / (R.factorial : ℝ)) *
              (k₀ * (q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) =
              (R : ℝ) ^ 2 * ((q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) := by
            rw [← hprod_k]; ring
          linarith
  rw [hid]
  exact Real.exp_lt_exp.mpr hq_lt |>.trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))

private lemma greedy_trace_uncovered_le_one {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (hw : 1 ≤ w) (hb1 : bCount R w 1 ≤ Fintype.card F + 1)
    (T : ConstructionBTrace F R w)
    (hTavg : ∀ m : Fin w,
      (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R)) (T.stepPts m ⟨0, by omega⟩) : ℝ))
    (hexp : Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-dMinus (Fintype.card F) R w +
          ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus (Fintype.card F) R w) +
      ∑ m ∈ Finset.Icc 1 w,
        ((bCount R m 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) +
      (R : ℝ) * Real.log (Fintype.card F)) < 2) :
    (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ 1 := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let g : Fin w → ℝ := fun m ↦
    gBound q R (m.1 + 1) - (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)
  have hg_le_den : ∀ m : Fin w, g m ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := fun m ↦ by
    have hbm : bCount R (m.1 + 1) 1 ≤ q + 1 :=
      (bCount_mono (by rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
                       exact Nat.mul_le_mul_right R m.isLt)).trans hb1
    have hgb := (gBound_nonneg_and_le hR hq2 hbm).2
    have hsub : 0 ≤ (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ) := by positivity
    dsimp [g]; linarith
  have hg_le : ∀ m : Fin w, ∀ B ∈ uncoveredSet (T.K m.castSucc : Set (PG F R)) \
      (T.hyp m : Set (PG F R)),
      g m ≤ ((affineGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard : ℝ) := by
    intro m B ⟨hB_unc, hBH⟩
    have hK_card : (T.K m.castSucc).card = (m.1 + 1) * R := by
      rw [T.card_K (by omega) m.castSucc, Fin.val_castSucc]
    have hgp := T.inGeneralPosition_K (by omega) m.castSucc
    have h1 := wideGammaUnion_ncard_ge hR (w := m.1 + 1) (by omega)
      (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp hB_unc hBH
    have h2 := wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard hR (w := m.1 + 1) (by omega) B
      (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp
    dsimp [g]; rw [gBound_def]; linarith
  have htrace := ncard_uncoveredSet_trace_le hR T hTavg hg_le_den hg_le
  have hfac_le : ∀ m : Fin w,
      1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
        Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := fun m ↦ by
    simpa [g] using one_sub_div_le_exp_repaired hR hq2 (w := m.1 + 1) (by omega) (G := g m) le_rfl
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hprod_le :
      (∏ m : Fin w, (1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤
        Real.exp (∑ m : Fin w, (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun m _ ↦ sub_nonneg.mpr ((div_le_one hden_pos).mpr (hg_le_den m)))
      (fun m _ ↦ hfac_le m)
  have hre : ∀ f : ℕ → ℝ, (∑ m : Fin w, f (m.1 + 1)) = ∑ m ∈ Finset.Icc 1 w, f m := fun f ↦ by
    rw [Fin.sum_univ_eq_sum_range (f := fun m ↦ f (m + 1))]
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_eq :
      (∑ m : Fin w, (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) =
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
        ∑ m ∈ Finset.Icc 1 w,
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    rw [Finset.sum_add_distrib, hre (fun m ↦
      ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))]
    congr 1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hRfac_ne : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum1 : (∑ m : Fin w, -((m.1 : ℝ) ^ (R - 1))) =
        -(∑ u ∈ Finset.Ico 1 w, (u : ℝ) ^ (R - 1)) := by
      rw [Finset.sum_neg_distrib]; congr 1
      rw [Fin.sum_univ_eq_sum_range (f := fun m ↦ (m : ℝ) ^ (R - 1))]
      rcases eq_or_lt_of_le hw with hw_eq | hw2
      · rw [← hw_eq]; simp [zero_pow (by omega : R - 1 ≠ 0)]
      · have hIco : Finset.Ico 1 w = Finset.Icc 1 (w - 1) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        have hr0 : Finset.range w = insert 0 (Finset.Icc 1 (w - 1)) := by
          ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIco, hr0, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : R - 1 ≠ 0),
          zero_add]
    have hsum2 :
        (∑ m : Fin w, (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
            (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) =
          ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            ((∑ m ∈ Finset.Icc 1 w, (m : ℝ) ^ (2 * R - 2)) / (2 * (q : ℝ) ^ 2)) := by
      rw [hre (fun m ↦ ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
        (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))), ← Finset.sum_div, ← Finset.sum_mul]; ring
    rw [hsum1, hsum2, dMinus_eq_sum_Ico hR hw, dPlus_eq_sum_Icc hR]
    field_simp [hRfac_ne, hq1_ne, hq_pos.ne']
  rw [hsum_eq] at hprod_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_eq : (q : ℝ) ^ R = Real.exp ((R : ℝ) * Real.log q) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos R)]
  have hlt2 : ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) < 2 := by
    calc
      ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ)
          ≤ (q : ℝ) ^ R * ∏ m : Fin w, (1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := htrace
      _ ≤ (q : ℝ) ^ R * Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
            ∑ m ∈ Finset.Icc 1 w,
              ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
            ∑ m ∈ Finset.Icc 1 w,
              ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
            (R : ℝ) * Real.log q) := by rw [hqR_eq, ← Real.exp_add]; congr 1; ring
      _ < 2 := hexp
  have hnat : (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard < 2 := by exact_mod_cast hlt2
  omega

private lemma eventually_single_bound_aux {R : ℕ} (hR : 3 ≤ R) :
    ∀ᶠ q : ℕ in Filter.atTop,
      let B : ℝ := (R : ℝ) * cNew R * (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) +
        (3 * (R : ℝ) + 1)
      B ≤ (q : ℝ) + 1 ∧ B ^ (R - 1) < (q : ℝ) ^ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hcNew_nonneg : 0 ≤ cNew R := by rw [cNew_def]; positivity
  let C : ℝ := (R : ℝ) * cNew R + (3 * (R : ℝ) + 1)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hp1_neg : 2 / (R : ℝ) - 1 < 0 := by
    rw [sub_lt_zero, div_lt_one hR_pos]; exact_mod_cast (by omega : 2 < R)
  have hp2_neg : -(2 / (R : ℝ)) < 0 := neg_neg_of_pos (by positivity)
  have ht1 := ((tendsto_rpow_neg_atTop (show 0 < 1 - 2 / (R : ℝ) by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht1
  have ht2 := ((tendsto_rpow_neg_atTop (show 0 < 2 / (R : ℝ) by positivity)).comp
    tendsto_natCast_atTop_atTop).const_mul (C ^ (R - 1))
  rw [mul_zero] at ht2
  filter_upwards [Filter.eventually_ge_atTop 2,
    ht1.eventually (gt_mem_nhds zero_lt_one),
    ht2.eventually (gt_mem_nhds zero_lt_one)] with q hq2 h1 h2
  dsimp only
  set B : ℝ := (R : ℝ) * cNew R * (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) +
    (3 * (R : ℝ) + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlog_le : Real.log (q : ℝ) ≤ (q : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hrpow_log : (Real.log (q : ℝ)) ^ (1 / (R : ℝ)) ≤ (q : ℝ) ^ (1 / (R : ℝ)) :=
    Real.rpow_le_rpow (Real.log_nonneg hq1) hlog_le (by positivity)
  have hprod_le : (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) ≤
      (q : ℝ) ^ (2 / (R : ℝ)) := by
    calc
      (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ))
          ≤ (q : ℝ) ^ (1 / (R : ℝ)) * (q : ℝ) ^ (1 / (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_log (by positivity)
      _ = (q : ℝ) ^ (2 / (R : ℝ)) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
  have h1_le_qpow : (1 : ℝ) ≤ (q : ℝ) ^ (2 / (R : ℝ)) := Real.one_le_rpow hq1 (by positivity)
  have hB_le : B ≤ C * (q : ℝ) ^ (2 / (R : ℝ)) := by
    dsimp [B, C]
    have hm := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hR_pos.le hcNew_nonneg)
    nlinarith
  have hCq_lt_q : C * (q : ℝ) ^ (2 / (R : ℝ)) < (q : ℝ) := by
    have hrew : C * ((q : ℝ) ^ (-(1 - 2 / (R : ℝ)))) = C * (q : ℝ) ^ (2 / (R : ℝ)) / (q : ℝ) := by
      rw [show -(1 - 2 / (R : ℝ)) = 2 / (R : ℝ) - 1 by ring, Real.rpow_sub hq_pos, Real.rpow_one,
        mul_div_assoc]
    have hdiv : C * (q : ℝ) ^ (2 / (R : ℝ)) / (q : ℝ) < 1 := by
      dsimp [Function.comp_def] at h1
      rwa [hrew] at h1
    exact (div_lt_one hq_pos).mp hdiv
  have hBpow_lt : B ^ (R - 1) < (q : ℝ) ^ 2 := by
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hR_pos.le hcNew_nonneg)
        (by positivity)) (Real.rpow_nonneg (Real.log_nonneg hq1) _)) (by positivity)
    have hpow1 : B ^ (R - 1) ≤ C ^ (R - 1) * (q : ℝ) ^ (2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) := by
      calc
        B ^ (R - 1) ≤ (C * (q : ℝ) ^ (2 / (R : ℝ))) ^ (R - 1) :=
          pow_le_pow_left₀ hB_nonneg hB_le (R - 1)
        _ = C ^ (R - 1) * (q : ℝ) ^ (2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (2 / (R : ℝ))),
            ← Real.rpow_mul hq_pos.le]
          congr 2; ring
    have hexp_eq : 2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ) - 2 = -(2 / (R : ℝ)) := by
      have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ R)]
        norm_num
      rw [hcast]; field_simp [hR_pos.ne']; ring
    have hrew2 : C ^ (R - 1) * (q : ℝ) ^ (-(2 / (R : ℝ))) =
        C ^ (R - 1) * (q : ℝ) ^ (2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) / (q : ℝ) ^ 2 := by
      have hq2_rpow : (q : ℝ) ^ (2 : ℕ) = (q : ℝ) ^ (2 : ℝ) := by norm_cast
      rw [← hexp_eq, Real.rpow_sub hq_pos, hq2_rpow, mul_div_assoc]
      ring
    have hdiv2 : C ^ (R - 1) * (q : ℝ) ^ (2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) / (q : ℝ) ^ 2 < 1 := by
      dsimp [Function.comp_def] at h2
      rwa [hrew2] at h2
    exact hpow1.trans_lt ((div_lt_one (pow_pos hq_pos 2)).mp hdiv2)
  exact ⟨by linarith, hBpow_lt⟩

/-- For any fixed covering radius `3 ≤ R`, all sufficiently large finite fields `F`
(`q := Fintype.card F`) admit an `(R - 1)`-saturating point set `S ⊆ PG F R` of size `n ≤ q + 1`
whose associated linear code `codeOfPointSet e` is an almost MDS `[n, n - (R + 1), R + 1]_F R`
covering code with `n ≤ R * cNew R * q^(1 / R) * (log q)^(1 / R) + (3 * R + 1)`, bounding both
`minSaturatingSize F R (R - 1)` and `lengthFun F (R + 1) R`. -/
theorem eventually_exists_amds_saturating_and_coveringCode {R : ℕ} (hR : 3 ≤ R) :
    ∃ Q₀ : ℕ, ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
      Q₀ ≤ Fintype.card F →
        ∃ (S : Finset (PG F R)) (n : ℕ) (e : Fin n ≃ S),
          S.card = n ∧
          IsSaturatingSet (S : Set (PG F R)) (R - 1) ∧
          IsCoveringCodeWithDist (codeOfPointSet e) (R + 1) (R + 1) R ∧
          TauCeti.IsAMDS (codeOfPointSet e) ∧
          n ≤ Fintype.card F + 1 ∧
          (n : ℝ) ≤ (R : ℝ) * cNew R * (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) *
              (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + (3 * (R : ℝ) + 1) ∧
          (minSaturatingSize F R (R - 1) : ℝ) ≤
            (R : ℝ) * cNew R * (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) *
              (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + (3 * (R : ℝ) + 1) ∧
          (lengthFun F (R + 1) R : ℝ) ≤
            (R : ℝ) * cNew R * (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) *
              (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + (3 * (R : ℝ) + 1) := by
  let k₀ : ℝ := (R.factorial : ℝ) / (R : ℝ) ^ (R - 2)
  have hk₀_pos : 0 < k₀ := by dsimp [k₀]; positivity
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp <|
    (Filter.eventually_ge_atTop (max 2 (bCount R 1 2))).and <|
    (eventually_stepCount_feasible hk₀_pos hR).and <|
    (eventually_opt_exp_lt_two hR).and (eventually_single_bound_aux hR)
  refine ⟨Q₀, fun F _ _ _ hcard ↦ ?_⟩
  set q : ℕ := Fintype.card F
  obtain ⟨hq_max, ⟨hskew_k, hb1_k, hsuff_k⟩, hexp_k, hB_q1, hB_pow⟩ := hQ₀ q hcard
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq_max
  have hb12 : bCount R 1 2 ≤ q := (le_max_right _ _).trans hq_max
  have hopt_eq : optStepCount R q = stepCount k₀ R q := optStepCount_eq_stepCount (by omega) hq2
  let w : ℕ := optStepCount R q
  have hw1 : 1 ≤ w := by dsimp [w]; rw [optStepCount_def]; omega
  have hskew : w * R < Fintype.card F + 1 := by simpa [w, q, hopt_eq] using hskew_k
  have hb1 : bCount R w 1 ≤ Fintype.card F + 1 := by simpa [w, q, hopt_eq] using hb1_k
  have hsuff : (bCount R w R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) := by
    simpa [w, q, hopt_eq] using hsuff_k
  obtain ⟨T, _, hTavg, _, hngp_comp⟩ := exists_amds_constructionBTrace (F := F) hR hw1
    (card_stdStartingSet F R) (inGeneralPosition_stdStartingSet F R) hb12 hskew hsuff
  have hunc : (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ 1 :=
    greedy_trace_uncovered_le_one hR hw1 hb1 T hTavg (by simpa [w, q, hopt_eq] using hexp_k)
  let S : Finset (PG F R) := completionSet (T.K (Fin.last w))
  let n : ℕ := S.card
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hn_eq : n = (w + 1) * R + (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard :=
    (T.completionSet_last_card_and_covered (by omega)).1
  have hn_bound : (n : ℝ) ≤ (R : ℝ) * cNew R * (q : ℝ) ^ (1 / (R : ℝ)) *
      (Real.log q) ^ (1 / (R : ℝ)) + (3 * (R : ℝ) + 1) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hcNew_nonneg : 0 ≤ cNew R := by rw [cNew_def]; positivity
    have harg_nonneg : 0 ≤ cNew R * ((q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) :=
      mul_nonneg hcNew_nonneg
        (Real.rpow_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hq1)) _)
    have hceil := Nat.ceil_lt_add_one harg_nonneg
    have hw_lt : (w : ℝ) < cNew R * ((q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) + 2 := by
      dsimp [w]; rw [optStepCount_def]; push_cast; linarith
    have hrpow_mul : ((q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) =
        (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) :=
      Real.mul_rpow (by positivity) (Real.log_nonneg hq1)
    rw [hrpow_mul] at hw_lt
    have huncR : ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) ≤ 1 := by
      exact_mod_cast hunc
    have hn_cast : (n : ℝ) = ((w : ℝ) + 1) * (R : ℝ) +
        ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) := by
      rw [hn_eq]; push_cast; ring
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hmul_lt : ((w : ℝ) + 1) * (R : ℝ) <
        (cNew R * (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) + 3) * (R : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hR_pos
    linarith
  have hn_le_q1 : n ≤ q + 1 := by
    have : (n : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hchoose_lt : Nat.choose S.card (R - 1) * theta (R - 2) q < theta R q := by
    have hch_pow : Nat.choose n (R - 1) ≤ n ^ (R - 1) := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n (R - 1))
    have hch_lt_q2 : Nat.choose n (R - 1) < q ^ 2 := by
      have h1 : (Nat.choose n (R - 1) : ℝ) ≤ (n : ℝ) ^ (R - 1) := by exact_mod_cast hch_pow
      have h2 : (n : ℝ) ^ (R - 1) ≤ ((R : ℝ) * cNew R * (q : ℝ) ^ (1 / (R : ℝ)) *
          (Real.log q) ^ (1 / (R : ℝ)) + (3 * (R : ℝ) + 1)) ^ (R - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_bound (R - 1)
      have h3 : (Nat.choose n (R - 1) : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by
        push_cast; exact (h1.trans h2).trans_lt hB_pow
      exact_mod_cast h3
    have hth1 : theta (R - 1) q = q * theta (R - 2) q + 1 := by
      simpa [show R - 2 + 1 = R - 1 by omega] using theta_succ_eq_mul_add_one (R - 2) hq2
    have hth2 : theta R q = q ^ 2 * theta (R - 2) q + q + 1 := by
      have h := theta_succ_eq_mul_add_one (R - 1) hq2
      rw [show R - 1 + 1 = R by omega, hth1] at h
      linarith [show q * (q * theta (R - 2) q + 1) + 1 = q ^ 2 * theta (R - 2) q + q + 1 by ring]
    have hmul_le : Nat.choose n (R - 1) * theta (R - 2) q ≤ q ^ 2 * theta (R - 2) q :=
      Nat.mul_le_mul_right _ hch_lt_q2.le
    change Nat.choose n (R - 1) * theta (R - 2) q < theta R q
    omega
  obtain ⟨hsat, hgp, _, _, _, _⟩ :=
    constructionB_completion_code_amds_or_mds hR T e hunc hchoose_lt
  obtain ⟨hcov_dist, hamds⟩ :=
    isCoveringCodeWithDist_codeOfPointSet_of_not_inGeneralPosition e (by omega) hsat hgp hngp_comp
  have hmin_le : minSaturatingSize F R (R - 1) ≤ n := by
    have := minSaturatingSize_le hsat
    rwa [Set.ncard_coe_finset] at this
  have hlen_le : lengthFun F (R + 1) R ≤ n :=
    lengthFun_le (isCoveringCodeWithDist_iff.mp hcov_dist).1
  have hminR : (minSaturatingSize F R (R - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmin_le
  have hlenR : (lengthFun F (R + 1) R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le
  exact ⟨S, n, e, rfl, hsat, hcov_dist, hamds, hn_le_q1, hn_bound,
    hminR.trans hn_bound, hlenR.trans hn_bound⟩

/-- Asymptotic equivalence `cNew R ~ 1 / exp 1` as `R → ∞`. -/
theorem cNew_isEquivalent_one_div_exp :
    Asymptotics.IsEquivalent Filter.atTop cNew (fun _ : ℕ ↦ 1 / Real.exp 1) := by
  have hne : (1 / Real.exp 1 : ℝ) ≠ 0 := one_div_ne_zero (Real.exp_ne_zero 1)
  have hdiv := tendsto_cNew_one_div_exp.div_const (1 / Real.exp 1)
  rw [div_self hne] at hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine hdiv.congr fun R ↦ ?_
  simp [mul_comm]

/-- Asymptotic equivalence `R * cNew R ~ R / exp 1` as `R → ∞` for the single-block and lifted
leading constant. -/
theorem mul_cNew_isEquivalent_div_exp :
    Asymptotics.IsEquivalent Filter.atTop
      (fun R : ℕ ↦ (R : ℝ) * cNew R) (fun R : ℕ ↦ (R : ℝ) / Real.exp 1) := by
  have h := (Asymptotics.IsEquivalent.refl (l := Filter.atTop)
    (u := fun R : ℕ ↦ (R : ℝ))).mul cNew_isEquivalent_one_div_exp
  exact h.congr_right (Filter.Eventually.of_forall fun R ↦ by dsimp; ring)

/-- Prime-power single-block upper bound (`3 ≤ R`): for all sufficiently large prime powers `q`,
`qMinSaturatingSize q R (R - 1) = qLengthFun q (R + 1) R ≤ R * cNew R * q^(1 / R) *
(log q)^(1 / R) + (3 * R + 1)`, where the additive term `3 * R + 1` is both `o(q^(1 / R))` and
`o(q)`. -/
theorem qMinSaturatingSize_and_qLengthFun_single_bound {R : ℕ} (hR : 3 ≤ R) :
    (∀ᶠ q : ℕ in Filter.atTop, IsPrimePow q →
      qMinSaturatingSize q R (R - 1) = qLengthFun q (R + 1) R ∧
      (qMinSaturatingSize q R (R - 1) : ℝ) ≤
        (R : ℝ) * cNew R * (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) +
          (3 * (R : ℝ) + 1)) ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun _ : ℕ ↦ 3 * (R : ℝ) + 1) (fun q : ℕ ↦ (q : ℝ) ^ (1 / (R : ℝ))) ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun _ : ℕ ↦ 3 * (R : ℝ) + 1) (fun q : ℕ ↦ (q : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Q₀, hQ₀⟩ := eventually_exists_amds_saturating_and_coveringCode hR
    filter_upwards [Filter.eventually_ge_atTop Q₀] with q hq hp
    obtain ⟨p, k, hp_prime, hk_pos, rfl⟩ := (isPrimePow_nat_iff q).mp hp
    let _ : Fact p.Prime := ⟨hp_prime⟩
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
    let _ : DecidableEq (GaloisField p k) := Classical.decEq (GaloisField p k)
    have hcard : Fintype.card (GaloisField p k) = p ^ k := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk_pos.ne']
    obtain ⟨_, _, _, _, _, _, _, _, _, hmin_le, _⟩ := hQ₀ (GaloisField p k) (hcard.symm ▸ hq)
    have hR1 : R + 1 - 1 = R := by omega
    have hR2 : 1 ≤ R := by omega
    have heq : qMinSaturatingSize (p ^ k) R (R - 1) = qLengthFun (p ^ k) (R + 1) R := by
      have h0 := (qLengthFun_eq_qMinSaturatingSize hp hR2 (by omega : R ≤ R + 1)).symm
      simpa [hR1] using h0
    refine ⟨heq, ?_⟩
    rw [← hcard, qMinSaturatingSize_eq_minSaturatingSize]
    simpa [hcard] using hmin_le
  · refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with q hq1 h0
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      exact absurd h0 (Real.rpow_pos_of_pos hq_pos _).ne'
    · have ht := ((tendsto_rpow_neg_atTop (one_div_pos.mpr hR_pos)).comp
        tendsto_natCast_atTop_atTop).const_mul (3 * (R : ℝ) + 1)
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with q hq1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      simp only [Function.comp_def, Real.rpow_neg hq_pos.le, div_eq_mul_inv]
  · refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with q hq1 h0
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      exact absurd h0 hq_pos.ne'
    · have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (3 * (R : ℝ) + 1)
      rw [mul_zero] at ht
      exact ht.congr fun q ↦ by simp [div_eq_mul_inv]

/-! ### 3. Lifted multi-block family and headline upper bounds (`r = t * R + 1`) -/

/-- Explicit lower-order remainder `(3 * R + 1) * q^(t - 1) + R * ((q^(t - 1) - 1) / (q - 1))` in
the lifted covering-code length upper bound at codimension `r = t * R + 1`. -/
noncomputable def repairedRemainder (R t q : ℕ) : ℝ :=
  (3 * (R : ℝ) + 1) * (q : ℝ) ^ (t - 1) +
    (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1))

/-- Definitional expansion of `repairedRemainder`. -/
theorem repairedRemainder_def (R t q : ℕ) :
    repairedRemainder R t q =
      (3 * (R : ℝ) + 1) * (q : ℝ) ^ (t - 1) +
        (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1)) := by
  rfl

/-- For fixed `3 ≤ R` and `1 ≤ t` (`r := t * R + 1`), `repairedRemainder R t q` is
`o(q^((r - R) / R))` as `q → ∞`. -/
theorem repairedRemainder_isLittleO {R t : ℕ} (hR : 3 ≤ R) (ht : 1 ≤ t) :
    Asymptotics.IsLittleO Filter.atTop
      (fun q : ℕ ↦ repairedRemainder R t q)
      (fun q : ℕ ↦ (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsub_eq : t * R + 1 - R = (t - 1) * R + 1 := by
    have hmul : (t - 1) * R + R = t * R := by
      simpa [Nat.add_mul, one_mul] using congrArg (· * R) (Nat.sub_add_cancel ht)
    omega
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with q hq1 h0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    exact absurd h0 (Real.rpow_pos_of_pos hq_pos _).ne'
  · have htend := ((tendsto_rpow_neg_atTop (one_div_pos.mpr hR_pos)).comp
      tendsto_natCast_atTop_atTop).const_mul (4 * (R : ℝ) + 1)
    rw [mul_zero] at htend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hpow1 : (1 : ℝ) ≤ (q : ℝ) ^ (t - 1) := one_le_pow₀ (by linarith)
      have hrem_nonneg : 0 ≤ repairedRemainder R t q := by
        rw [repairedRemainder_def]
        exact add_nonneg (by positivity)
          (mul_nonneg hR_pos.le (div_nonneg (by linarith) (by linarith)))
      exact div_nonneg hrem_nonneg (Real.rpow_pos_of_pos (by linarith) _).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hpow1 : (1 : ℝ) ≤ (q : ℝ) ^ (t - 1) := one_le_pow₀ (by linarith)
      have hgeom_le : ((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1) ≤ (q : ℝ) ^ (t - 1) := by
        have h1 : ((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1) ≤ (q : ℝ) ^ (t - 1) - 1 :=
          div_le_self (by linarith) (by linarith)
        linarith
      have hrem_le : repairedRemainder R t q ≤ (4 * (R : ℝ) + 1) * (q : ℝ) ^ (t - 1) := by
        rw [repairedRemainder_def]
        nlinarith [mul_le_mul_of_nonneg_left hgeom_le hR_pos.le]
      have hexp : (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) = ((t - 1 : ℕ) : ℝ) + 1 / (R : ℝ) := by
        rw [hsub_eq]; push_cast; field_simp [hR_pos.ne']
      calc
        repairedRemainder R t q / (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ))
            ≤ ((4 * (R : ℝ) + 1) * (q : ℝ) ^ (t - 1)) /
                (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) :=
          div_le_div_of_nonneg_right hrem_le (Real.rpow_pos_of_pos hq_pos _).le
        _ = (4 * (R : ℝ) + 1) * (q : ℝ) ^ (-(1 / (R : ℝ))) := by
          rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast, mul_div_assoc]
          congr 1
          rw [div_mul_eq_div_div, div_self (pow_ne_zero _ hq_pos.ne'), one_div,
            Real.rpow_neg hq_pos.le]

/-- Explicit covering-code family witness across all `1 ≤ t` for fixed `3 ≤ R`: there exists `Q₀`
depending only on `R` such that for every `1 ≤ t` and every finite field `F` with
`Q₀ ≤ Fintype.card F` (`q := Fintype.card F`, `r := t * R + 1`), `lengthFun F r R =
minSaturatingSize F (t * R) (R - 1)` and there exists an `[n, n - r]_F R` linear covering code `C`
(which at `t = 1` is an almost MDS `[n, n - (R + 1), R + 1]_F R` code) of length bounded by
`R * cNew R * q^((r - R) / R) * (log q)^(1 / R) + repairedRemainder R t q`. -/
theorem eventually_exists_coveringCode_family_tR_add_one {R : ℕ} (hR : 3 ≤ R) :
    ∃ Q₀ : ℕ, ∀ {t : ℕ}, 1 ≤ t →
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        Q₀ ≤ Fintype.card F →
          lengthFun F (t * R + 1) R = minSaturatingSize F (t * R) (R - 1) ∧
          (∃ (n : ℕ) (C : TauCeti.LinearCode F (Fin n)),
            IsCoveringCode C (t * R + 1) R ∧
            (t = 1 → IsCoveringCodeWithDist C (R + 1) (R + 1) R ∧ TauCeti.IsAMDS C) ∧
            (n : ℝ) ≤ (R : ℝ) * cNew R *
                (Fintype.card F : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) *
                (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) +
              repairedRemainder R t (Fintype.card F)) ∧
          (lengthFun F (t * R + 1) R : ℝ) ≤
            (R : ℝ) * cNew R *
                (Fintype.card F : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) *
                (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) +
              repairedRemainder R t (Fintype.card F) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_exists_amds_saturating_and_coveringCode hR
  refine ⟨max Q₀ 2, fun {t} ht F _ _ _ hcard ↦ ?_⟩
  set q : ℕ := Fintype.card F
  have hqQ₀ : Q₀ ≤ q := (le_max_left _ _).trans hcard
  have hq2 : 2 ≤ q := (le_max_right _ _).trans hcard
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hlen_eq : lengthFun F (t * R + 1) R = minSaturatingSize F (t * R) (R - 1) := by
    have hr_ge : R ≤ t * R + 1 := by have := Nat.mul_le_mul_right R ht; omega
    simpa using lengthFun_eq_minSaturatingSize F (by omega) hr_ge
  obtain ⟨S, n₀, e, _, _, hC₀_dist, hC₀_amds, hn₀_q, hn₀_bound, _, _⟩ := hQ₀ F hqQ₀
  suffices hex : ∃ (n : ℕ) (C : TauCeti.LinearCode F (Fin n)),
      IsCoveringCode C (t * R + 1) R ∧
      (t = 1 → IsCoveringCodeWithDist C (R + 1) (R + 1) R ∧ TauCeti.IsAMDS C) ∧
      (n : ℝ) ≤ (R : ℝ) * cNew R * (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) *
          (Real.log q) ^ (1 / (R : ℝ)) + repairedRemainder R t q by
    obtain ⟨n, C, hC, h1, hn_le⟩ := hex
    have hlen_le : (lengthFun F (t * R + 1) R : ℝ) ≤ (n : ℝ) := by exact_mod_cast lengthFun_le hC
    exact ⟨hlen_eq, ⟨n, C, hC, h1, hn_le⟩, hlen_le.trans hn_le⟩
  rcases eq_or_lt_of_le ht with rfl | ht2
  · refine ⟨n₀, codeOfPointSet e, ?_, fun _ ↦ ⟨hC₀_dist, hC₀_amds⟩, ?_⟩
    · simpa using (isCoveringCodeWithDist_iff.mp hC₀_dist).1
    · have hrem1 : repairedRemainder R 1 q = 3 * (R : ℝ) + 1 := by
        rw [repairedRemainder_def]; simp
      have hexp1 : ((1 * R + 1 - R : ℕ) : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by
        rw [show 1 * R + 1 - R = 1 by omega]; simp
      rw [hrem1, hexp1]
      exact hn₀_bound
  · obtain ⟨C, hC⟩ :=
      exists_isCoveringCode_qm1_nat hn₀_q (isCoveringCodeWithDist_iff.mp hC₀_dist).1 (t - 1)
    have hcodim : (R + 1) + R * (t - 1) = t * R + 1 := by
      have hmul : R * (t - 1) + R = t * R := by
        calc
          R * (t - 1) + R = R * ((t - 1) + 1) := by ring
          _ = t * R := by rw [Nat.sub_add_cancel ht, mul_comm]
      omega
    rw [hcodim] at hC
    let n : ℕ := n₀ * q ^ (t - 1) + R * ((q ^ (t - 1) - 1) / (q - 1))
    refine ⟨n, C, hC, fun h ↦ absurd h (by omega), ?_⟩
    have hdiv_cast : (((q ^ (t - 1) - 1) / (q - 1) : ℕ) : ℝ) =
        ((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1) := by
      have hth : (q ^ (t - 1) - 1) / (q - 1) = theta (t - 2) q := by
        rw [theta_def, show t - 2 + 1 = t - 1 by omega]
      have hmul := sub_one_mul_theta (t - 2) (q := q) (by omega)
      rw [show t - 2 + 1 = t - 1 by omega] at hmul
      have hmulR : ((q : ℝ) - 1) * (theta (t - 2) q : ℝ) = (q : ℝ) ^ (t - 1) - 1 := by
        have hc := congrArg (Nat.cast (R := ℝ)) hmul
        rwa [Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one] at hc
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      rw [hth, ← hmulR, mul_div_cancel_left₀ _ hq1_ne]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsub_eq : t * R + 1 - R = (t - 1) * R + 1 := by
      have hmul : (t - 1) * R + R = t * R := by
        simpa [Nat.add_mul, one_mul] using congrArg (· * R) (Nat.sub_add_cancel ht)
      omega
    have hpow_comb : (q : ℝ) ^ (1 / (R : ℝ)) * (q : ℝ) ^ (t - 1) =
        (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) := by
      rw [← Real.rpow_natCast (q : ℝ) (t - 1), ← Real.rpow_add hq_pos]
      congr 1
      rw [hsub_eq]; push_cast; field_simp [hR_pos.ne']; ring
    have hmul_n₀ := mul_le_mul_of_nonneg_right hn₀_bound (pow_nonneg hq_pos.le (t - 1))
    have hn_cast : (n : ℝ) = (n₀ : ℝ) * (q : ℝ) ^ (t - 1) +
        (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1)) := by
      dsimp [n]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, hdiv_cast]
    rw [hn_cast, repairedRemainder_def]
    calc
      (n₀ : ℝ) * (q : ℝ) ^ (t - 1) + (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1))
          ≤ ((R : ℝ) * cNew R * (q : ℝ) ^ (1 / (R : ℝ)) * (Real.log q) ^ (1 / (R : ℝ)) +
              (3 * (R : ℝ) + 1)) * (q : ℝ) ^ (t - 1) +
              (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1)) := by linarith
      _ = (R : ℝ) * cNew R * ((q : ℝ) ^ (1 / (R : ℝ)) * (q : ℝ) ^ (t - 1)) *
            (Real.log q) ^ (1 / (R : ℝ)) +
            ((3 * (R : ℝ) + 1) * (q : ℝ) ^ (t - 1) +
              (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1))) := by ring
      _ = (R : ℝ) * cNew R * (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) *
            (Real.log q) ^ (1 / (R : ℝ)) +
            ((3 * (R : ℝ) + 1) * (q : ℝ) ^ (t - 1) +
              (R : ℝ) * (((q : ℝ) ^ (t - 1) - 1) / ((q : ℝ) - 1))) := by rw [hpow_comb]

/-- Prime-power asymptotic upper bound on `qLengthFun q (t * R + 1) R` and
`qMinSaturatingSize q (t * R) (R - 1)` (`3 ≤ R`, `1 ≤ t`): `repairedRemainder R t q` is
`o(q^((r - R) / R))` (`r := t * R + 1`), and for all sufficiently large prime powers `q`,
`qLengthFun q r R = qMinSaturatingSize q (t * R) (R - 1) ≤ R * cNew R * q^((r - R) / R) *
(log q)^(1 / R) + repairedRemainder R t q`. -/
theorem qLengthFun_tR_add_one_asymptotic_bound {R t : ℕ} (hR : 3 ≤ R) (ht : 1 ≤ t) :
    Asymptotics.IsLittleO Filter.atTop
      (fun q : ℕ ↦ repairedRemainder R t q)
      (fun q : ℕ ↦ (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ))) ∧
    ∀ᶠ q : ℕ in Filter.atTop, IsPrimePow q →
      qLengthFun q (t * R + 1) R = qMinSaturatingSize q (t * R) (R - 1) ∧
      (qLengthFun q (t * R + 1) R : ℝ) ≤
        (R : ℝ) * cNew R * (q : ℝ) ^ (((t * R + 1 - R : ℕ) : ℝ) / (R : ℝ)) *
            (Real.log q) ^ (1 / (R : ℝ)) +
          repairedRemainder R t q := by
  refine ⟨repairedRemainder_isLittleO hR ht, ?_⟩
  obtain ⟨Q₀, hQ₀⟩ := eventually_exists_coveringCode_family_tR_add_one hR
  filter_upwards [Filter.eventually_ge_atTop Q₀] with q hq hp
  obtain ⟨p, k, hp_prime, hk_pos, rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  let _ : DecidableEq (GaloisField p k) := Classical.decEq (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk_pos.ne']
  obtain ⟨heq, _, hlen_le⟩ := hQ₀ ht (GaloisField p k) (hcard.symm ▸ hq)
  rw [← hcard, qLengthFun_eq_lengthFun, qMinSaturatingSize_eq_minSaturatingSize]
  exact ⟨heq, by simpa [hcard] using hlen_le⟩

/-- Concrete joint-satisfiability witness over `ZMod 7` at `R = 3, w = 1`: all hypotheses of
`exists_amds_constructionBTrace` hold simultaneously (`bCount 3 1 2 = 6 ≤ 7`, `1 * 3 < 8`,
`(bCount 3 1 3 : ℝ) + 7 = 17 < 57`), producing an explicit greedy `ConstructionBTrace (ZMod 7) 3 1`
whose completion fails `4`-general position, together with exact evaluations of `repairedRemainder`
at `(3, 1, 7)` and `(3, 2, 7)`. -/
theorem nonvacuity_amds_trace_zmod7 :
    repairedRemainder 3 1 7 = 10 ∧
      repairedRemainder 3 2 7 = 73 ∧
      let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      ∃ T : ConstructionBTrace (ZMod 7) 3 1,
        T.K 0 = stdStartingSet (ZMod 7) 3 ∧
        (∀ m : Fin 1,
          (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
              ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
            (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG (ZMod 7) 3))
              (T.stepPts m ⟨0, by omega⟩) : ℝ)) ∧
        ¬ Projectivization.InGeneralPosition 4
            (fun x : completionSet (T.K (Fin.last 1)) ↦ x.1) := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hb12 : bCount 3 1 2 ≤ Fintype.card (ZMod 7) := by
    rw [bCount_def, hcard]; decide
  have hskew : 1 * 3 < Fintype.card (ZMod 7) + 1 := by rw [hcard]; omega
  have hb13 : bCount 3 1 3 = 10 := by rw [bCount_def]; decide
  have hsuff : (bCount 3 1 3 : ℝ) + (Fintype.card (ZMod 7) : ℝ) <
      ((Fintype.card (ZMod 7) : ℝ) ^ 3 - 1) /
        ((Fintype.card (ZMod 7) : ℝ) ^ (3 - 2) - 1) := by
    rw [hb13, hcard]; norm_num
  obtain ⟨T, hT0, hTavg, _, hngp⟩ := exists_amds_constructionBTrace (F := ZMod 7) (R := 3)
    (w := 1) le_rfl le_rfl (card_stdStartingSet (ZMod 7) 3)
    (inGeneralPosition_stdStartingSet (ZMod 7) 3) hb12 hskew hsuff
  refine ⟨by rw [repairedRemainder_def]; norm_num,
    by rw [repairedRemainder_def]; norm_num,
    T, hT0, hTavg, hngp⟩

end Papers.arxiv_2310_02715
