module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Papers.arxiv_2301_05461.CoreComputation
public import Papers.arxiv_2301_05461.Characterizations

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2301_05461.ExamplesSelfDual

/-!
# Hypergraph Horn Functions: Implicate-Dual Majorants and Self Implicate-Duality

Section 5.5 of *Hypergraph Horn Functions* (`hypergraph_horn.tex`,
`arXiv:2301.05461v1`), using only standard Lean axioms inside `Papers.arxiv_2301_05461`:
- Majorants (`\label{t-Q4-solution}`, `\label{l-self-i-dual-majorant}`):
  `implicateDual_le_evalHornCNF_iff_forall_clause_not_ext`, `implicateDual_le_evalHornCNF_iff`,
  `implicateDual_circularCNF_le_iff`.
- Self implicate-duality & Erratum 4 (`\label{t-self-i-dual}`):
  `selfImplicateDual_imp`, `selfImplicateDual_iff_of_isHypergraphHorn`,
  `erratum_selfIDual_counterexample_fin_one`, `erratum_selfIDual_counterexample_fin_four`,
  `exists_nontrivial_selfImplicateDual_iff_witness_fin_five`.
- Complexity (`\label{t-Q4-solution}`, `\label{c-self-i-dual-co-NP}`):
  `inP_implicateDualMajorantLanguage`, `inP_implicateDualMajorantLanguage_definite`,
  `exists_implicateDualMajorantLanguage_witness`, `inCoNP_selfIDualLanguage`,
  `inCoNP_selfIDualLanguage_definite`, `exists_selfIDualLanguage_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability Finset

/-! ### 1. Implicate-Dual Majorants (`t-Q4-solution`, `l-self-i-dual-majorant`) -/

section MajorantDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Majorant clause-extension characterization (`t-Q4-solution`)**:
`implicateDual (evalHornCNF Γ)` is pointwise dominated by `evalHornCNF Ψ` if and only if no
clause `(A, v) ∈ Ψ` extends to an implicate set of `Γ` containing `v` and disjoint from `A`. -/
theorem implicateDual_le_evalHornCNF_iff_forall_clause_not_ext
    (Ψ Γ : Finset (Finset V × V)) :
    implicateDual (evalHornCNF Γ) ≤ evalHornCNF Ψ ↔
      ∀ c ∈ Ψ, ¬ ∃ I ∈ implicateSets (evalHornCNF Γ), {c.2} ⊆ I ∧ Disjoint I c.1 := by
  rw [le_iff_trueFinset_subset, trueFinset_implicateDual]
  constructor
  · rintro hle c hc ⟨I, hI, hvc, hIc⟩
    have htrue := mem_trueFinset_iff.mp
      (hle (mem_complFamily_iff.mpr (by rw [compl_compl]; exact hI)))
    exact (Finset.mem_compl.mp ((evalHornCNF_eq_true_iff.mp htrue) c hc
      (Finset.subset_compl_iff_disjoint_left.mpr hIc))) (hvc (Finset.mem_singleton_self c.2))
  · intro hno F hF
    rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff]
    intro c hc hsub
    by_contra hc2
    exact hno c hc ⟨Fᶜ, mem_complFamily_iff.mp hF,
      Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hc2),
      Finset.subset_compl_iff_disjoint_left.mp (by rw [compl_compl]; exact hsub)⟩

/-- **Majorant core characterization (`t-Q4-solution`)**: `implicateDual (evalHornCNF Γ) ≤
evalHornCNF Ψ` holds if and only if `c.2 ∉ implicateCoreFun (evalHornCNF Γ) c.1ᶜ` for every
clause `c ∈ Ψ`. -/
theorem implicateDual_le_evalHornCNF_iff (Ψ Γ : Finset (Finset V × V)) :
    implicateDual (evalHornCNF Γ) ≤ evalHornCNF Ψ ↔
      ∀ c ∈ Ψ, c.2 ∉ implicateCoreFun (evalHornCNF Γ) c.1ᶜ := by
  rw [implicateDual_le_evalHornCNF_iff_forall_clause_not_ext]
  refine forall₂_congr fun c _ ↦ not_congr ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨I, hI, hvc, hIc⟩
    exact subset_implicateCoreFun_of_mem_implicateSets hI
      (Finset.subset_compl_iff_disjoint_right.mpr hIc)
      (hvc (Finset.mem_singleton_self c.2))
  · exact ⟨implicateCoreFun (evalHornCNF Γ) c.1ᶜ,
      implicateCoreFun_mem_implicateSets (evalHornCNF Γ) c.1ᶜ,
      Finset.singleton_subset_iff.mpr hc,
      Finset.subset_compl_iff_disjoint_right.mp
        (implicateCoreFun_subset (evalHornCNF Γ) c.1ᶜ)⟩

private lemma sdiff_compl_eq_inter {A B : Finset V} : A \ Bᶜ = A ∩ B := by
  ext x; simp

/-- **Circular majorant criterion (`l-self-i-dual-majorant`)**: for any hypergraph `H`,
`implicateDual (evalHornCNF (circularCNF H)) ≤ evalHornCNF (circularCNF H)` if and only if
`(H₁ ∩ H₂).card ≠ 1` for all `H₁, H₂ ∈ H`. -/
theorem implicateDual_circularCNF_le_iff (H : Finset (Finset V)) :
    implicateDual (evalHornCNF (circularCNF H)) ≤ evalHornCNF (circularCNF H) ↔
      ∀ H₁ ∈ H, ∀ H₂ ∈ H, (H₁ ∩ H₂).card ≠ 1 := by
  rw [le_iff_trueFinset_subset, trueFinset_implicateDual]
  constructor
  · intro hle H₁ hH₁ H₂ hH₂
    have h1 := (evalHornCNF_circularCNF_eq_true_iff.mp (mem_trueFinset_iff.mp
      (hle (mem_complFamily_iff.mpr
        (by rw [compl_compl]; exact subset_implicateSets_circularCNF H hH₂))))) H₁ hH₁
    rwa [sdiff_compl_eq_inter] at h1
  · intro hcond S hS
    rw [mem_complFamily_iff] at hS
    rw [mem_trueFinset_iff]
    by_contra hnot
    obtain ⟨H₁, hH₁, hcard₁⟩ :=
      evalHornCNF_circularCNF_eq_false_iff.mp (Bool.eq_false_iff.mpr hnot)
    have hsdiff₁ : Sᶜ \ H₁ᶜ = H₁ \ S := by ext x; simp [and_comm]
    have hnot_true : H₁ᶜ ∉ trueFinset (evalHornCNF (circularCNF H)) := fun hT ↦
      card_sdiff_ne_one_of_mem_implicateSets hS hT (by rw [hsdiff₁]; exact hcard₁)
    rw [mem_trueFinset_iff, Bool.not_eq_true] at hnot_true
    obtain ⟨H₂, hH₂, hcard₂⟩ := evalHornCNF_circularCNF_eq_false_iff.mp hnot_true
    rw [sdiff_compl_eq_inter, Finset.inter_comm] at hcard₂
    exact hcond H₁ hH₁ H₂ hH₂ hcard₂

end MajorantDuality

/-! ### 2. Self Implicate-Duality Characterization, Erratum 4, and Witness (`t-self-i-dual`) -/

section SelfImplicateDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Necessity of conditions (a)–(b) for self implicate-duality (`t-self-i-dual`)**:
unconditionally for any Boolean function `h : Finset V → Bool`, if `implicateDual h = h`, then
`implicateSets h` satisfies `(H₁ ∩ H₂).card ≠ 1` for all `H₁, H₂ ∈ implicateSets h` and is
maximal in `2^V` with respect to that property. -/
theorem selfImplicateDual_imp {h : Finset V → Bool} (hdual : implicateDual h = h) :
    (∀ H₁ ∈ implicateSets h, ∀ H₂ ∈ implicateSets h, (H₁ ∩ H₂).card ≠ 1) ∧
      ∀ S : Finset V,
        (∀ H₁ ∈ insert S (implicateSets h), ∀ H₂ ∈ insert S (implicateSets h),
          (H₁ ∩ H₂).card ≠ 1) →
        S ∈ implicateSets h := by
  have hh : IsHypergraphHorn h := hdual ▸ isHypergraphHorn_implicateDual h
  have hm_eq : evalHornCNF (circularCNF (implicateSets h)) = h := by
    rw [← hypergraphHornMajorant_def, isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp hh]
  have hle : implicateDual (evalHornCNF (circularCNF (implicateSets h))) ≤
      evalHornCNF (circularCNF (implicateSets h)) := by rw [hm_eq, hdual]
  refine ⟨(implicateDual_circularCNF_le_iff (implicateSets h)).mp hle, fun S hS ↦ ?_⟩
  have hSc_true : h Sᶜ = true := by
    rw [← hm_eq, evalHornCNF_circularCNF_eq_true_iff]
    intro I hI
    have hne := hS I (Finset.mem_insert_of_mem hI) S (Finset.mem_insert_self S _)
    rwa [sdiff_compl_eq_inter]
  have hSc_dual : implicateDual h Sᶜ = true := hdual.symm ▸ hSc_true
  rwa [implicateDual_eq_true_iff, mem_complFamily_iff, compl_compl] at hSc_dual

omit [Fintype V] in
private lemma insert_inter_card_ne_one {F : Finset (Finset V)} {A : Finset V}
    (hF : ∀ H₁ ∈ F, ∀ H₂ ∈ F, (H₁ ∩ H₂).card ≠ 1) (hAA : (A ∩ A).card ≠ 1)
    (hAF : ∀ H ∈ F, (A ∩ H).card ≠ 1) :
    ∀ H₁ ∈ insert A F, ∀ H₂ ∈ insert A F, (H₁ ∩ H₂).card ≠ 1 := fun H₁ h₁ H₂ h₂ ↦ by
  rcases Finset.mem_insert.mp h₁ with rfl | h₁F
  · rcases Finset.mem_insert.mp h₂ with rfl | h₂F
    · exact hAA
    · exact hAF H₂ h₂F
  · rcases Finset.mem_insert.mp h₂ with rfl | h₂F
    · rw [Finset.inter_comm]; exact hAF H₁ h₁F
    · exact hF H₁ h₁F H₂ h₂F

/-- **Repaired self implicate-duality theorem (`t-self-i-dual`, Erratum 4)**: for a hypergraph Horn
function `h : Finset V → Bool` on a ground set with `Fintype.card V ≠ 1`, `implicateDual h = h` if
and only if `implicateSets h` satisfies `(H₁ ∩ H₂).card ≠ 1` for all `H₁, H₂ ∈ implicateSets h` and
is maximal in `2^V` with respect to that property. -/
theorem selfImplicateDual_iff_of_isHypergraphHorn {h : Finset V → Bool}
    (hh : IsHypergraphHorn h) (hV : Fintype.card V ≠ 1) :
    implicateDual h = h ↔
      (∀ H₁ ∈ implicateSets h, ∀ H₂ ∈ implicateSets h, (H₁ ∩ H₂).card ≠ 1) ∧
        ∀ S : Finset V,
          (∀ H₁ ∈ insert S (implicateSets h), ∀ H₂ ∈ insert S (implicateSets h),
            (H₁ ∩ H₂).card ≠ 1) →
          S ∈ implicateSets h := by
  refine ⟨selfImplicateDual_imp, ?_⟩
  rintro ⟨ha, hb⟩
  have hm_eq : evalHornCNF (circularCNF (implicateSets h)) = h := by
    rw [← hypergraphHornMajorant_def, isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp hh]
  have hle : implicateDual h ≤ h := by
    have hm_le := (implicateDual_circularCNF_le_iff (implicateSets h)).mpr ha
    rwa [hm_eq] at hm_le
  by_contra hne
  have hnot_ge : ¬ h ≤ implicateDual h := fun hge ↦ hne (le_antisymm hle hge)
  rw [le_iff_trueFinset_subset, Finset.not_subset] at hnot_ge
  obtain ⟨S, hS_true, hS_not⟩ := hnot_ge
  rw [trueFinset_implicateDual, mem_complFamily_iff] at hS_not
  rw [mem_trueFinset_iff] at hS_true
  have hS_inter : ∀ I ∈ implicateSets h, (I ∩ Sᶜ).card ≠ 1 := fun I hI ↦ by
    have hcard := card_sdiff_ne_one_of_mem_implicateSets hI (mem_trueFinset_iff.mpr hS_true)
    rwa [← sdiff_compl_eq_inter, compl_compl]
  by_cases hcard1 : Sᶜ.card = 1
  · obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcard1
    have hv_not : ∀ I ∈ implicateSets h, v ∉ I := fun I hI hvI ↦ hS_inter I hI <| by
      rw [show I ∩ Sᶜ = {v} from by
        rw [hvEq]; ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hxv⟩ ↦ hxv, fun hxv ↦ ⟨hxv ▸ hvI, hxv⟩⟩, Finset.card_singleton]
    exact hv_not Finset.univ (hb Finset.univ (insert_inter_card_ne_one ha (by simpa using hV)
      fun H hH ↦ by simpa [Finset.univ_inter] using ha H hH H hH)) (Finset.mem_univ v)
  · exact hS_not (hb Sᶜ (insert_inter_card_ne_one ha (by simpa using hcard1)
      fun H hH ↦ by rw [Finset.inter_comm]; exact hS_inter H hH))

/-- **Erratum 4 disproof (`Fin 1`)**: on `Fin 1`, the constant `true` Boolean function satisfies
`IsDefiniteHorn h` and `IsHypergraphHorn h`, and `implicateSets h` satisfies both (a) and (b) of
Theorem `t-self-i-dual`, yet `implicateDual h ≠ h`. -/
theorem erratum_selfIDual_counterexample_fin_one :
    ∃ h : Finset (Fin 1) → Bool,
      IsDefiniteHorn h ∧ IsHypergraphHorn h ∧
        (∀ H₁ ∈ implicateSets h, ∀ H₂ ∈ implicateSets h, (H₁ ∩ H₂).card ≠ 1) ∧
        (∀ S : Finset (Fin 1),
          (∀ H₁ ∈ insert S (implicateSets h), ∀ H₂ ∈ insert S (implicateSets h),
            (H₁ ∩ H₂).card ≠ 1) →
          S ∈ implicateSets h) ∧
        implicateDual h ≠ h := by
  let h : Finset (Fin 1) → Bool := fun _ ↦ true
  have hh_hg : IsHypergraphHorn h := ⟨∅, by ext X; simp [h]⟩
  have hh_imp : implicateSets h = {∅} := by
    ext I
    rw [mem_implicateSets_iff_forall_true_card_sdiff_ne_one, Finset.mem_singleton]
    simp only [mem_trueFinset_iff]
    exact (by decide : ∀ J : Finset (Fin 1),
      (∀ T : Finset (Fin 1), true = true → (J \ T).card ≠ 1) ↔ J = ∅) I
  refine ⟨h, hh_hg.isDefiniteHorn, hh_hg, ?_, ?_, fun hEq ↦ ?_⟩
  · intro H₁ h₁ H₂ h₂; rw [hh_imp] at h₁ h₂
    exact (by decide : ∀ A ∈ ({∅} : Finset (Finset (Fin 1))),
      ∀ B ∈ ({∅} : Finset (Finset (Fin 1))), (A ∩ B).card ≠ 1) H₁ h₁ H₂ h₂
  · intro S hS; rw [hh_imp] at hS ⊢
    exact (by decide : ∀ X : Finset (Fin 1),
      (∀ H₁ ∈ insert X ({∅} : Finset (Finset (Fin 1))),
        ∀ H₂ ∈ insert X ({∅} : Finset (Finset (Fin 1))), (H₁ ∩ H₂).card ≠ 1) →
      X ∈ ({∅} : Finset (Finset (Fin 1)))) S hS
  · have hdual0 : implicateDual h (∅ : Finset (Fin 1)) = false := by
      rw [implicateDual_eq_false_iff, mem_complFamily_iff, hh_imp, Finset.mem_singleton]
      decide
    exact Bool.false_ne_true (hdual0.symm.trans (congrFun hEq ∅))

private def err4Fin4Fun (S : Finset (Fin 4)) : Bool :=
  decide (S = ∅ ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨ S = Finset.univ)

private lemma err4Fin4Fun_isDefiniteHorn : IsDefiniteHorn err4Fin4Fun := by
  rw [isDefiniteHorn_iff_inter_closed]
  refine ⟨mem_trueFinset_iff.mpr (by rw [err4Fin4Fun]; decide), fun A hA B hB ↦ ?_⟩
  rw [mem_trueFinset_iff] at hA hB ⊢
  have hdec : ∀ X Y : Finset (Fin 4),
      err4Fin4Fun X = true → err4Fin4Fun Y = true → err4Fin4Fun (X ∩ Y) = true := by decide
  exact hdec A B hA hB

private lemma err4Fin4Fun_implicateSets :
    implicateSets err4Fin4Fun =
      Finset.univ.filter fun I : Finset (Fin 4) ↦ I.card ≠ 1 ∧ I.card ≠ 2 := by
  ext I
  rw [mem_implicateSets_iff_forall_true_card_sdiff_ne_one, Finset.mem_filter]
  simp only [Finset.mem_univ, mem_trueFinset_iff, true_and]
  exact (by decide : ∀ J : Finset (Fin 4),
    (∀ T : Finset (Fin 4), err4Fin4Fun T = true → (J \ T).card ≠ 1) ↔
      J.card ≠ 1 ∧ J.card ≠ 2) I

/-- **Erratum 4 disproof (`Fin 4`)**: on `Fin 4` (so `Fintype.card V ≠ 1`), there exists a definite
Horn function `h` whose `implicateSets h` satisfies both (a) and (b) of Theorem `t-self-i-dual`,
yet `implicateDual h ≠ h` (showing `IsHypergraphHorn h` cannot be weakened to `IsDefiniteHorn h`).
-/
theorem erratum_selfIDual_counterexample_fin_four :
    ∃ h : Finset (Fin 4) → Bool,
      IsDefiniteHorn h ∧
        (∀ H₁ ∈ implicateSets h, ∀ H₂ ∈ implicateSets h, (H₁ ∩ H₂).card ≠ 1) ∧
        (∀ S : Finset (Fin 4),
          (∀ H₁ ∈ insert S (implicateSets h), ∀ H₂ ∈ insert S (implicateSets h),
            (H₁ ∩ H₂).card ≠ 1) →
          S ∈ implicateSets h) ∧
        implicateDual h ≠ h := by
  let fam : Finset (Finset (Fin 4)) := Finset.univ.filter fun I ↦ I.card ≠ 1 ∧ I.card ≠ 2
  refine ⟨err4Fin4Fun, err4Fin4Fun_isDefiniteHorn, ?_, ?_, fun hEq ↦ ?_⟩
  · intro H₁ h₁ H₂ h₂; rw [err4Fin4Fun_implicateSets] at h₁ h₂
    exact (by decide : ∀ A ∈ fam, ∀ B ∈ fam, (A ∩ B).card ≠ 1) H₁ h₁ H₂ h₂
  · intro S hS; rw [err4Fin4Fun_implicateSets] at hS ⊢
    exact (by decide : ∀ X : Finset (Fin 4),
      (∀ H₁ ∈ insert X fam, ∀ H₂ ∈ insert X fam, (H₁ ∩ H₂).card ≠ 1) → X ∈ fam) S hS
  · have hdual : implicateDual err4Fin4Fun ({0} : Finset (Fin 4)) = true := by
      rw [implicateDual_eq_true_iff, mem_complFamily_iff, err4Fin4Fun_implicateSets]; decide
    exact Bool.false_ne_true ((by decide : err4Fin4Fun ({0} : Finset (Fin 4)) = false).symm.trans
      ((congrFun hEq {0}).symm.trans hdual))

/-- Joint intended-domain witness on `Fin 5`: `evalHornCNF (circularCNF exSelfDualH)` is a
nontrivial hypergraph Horn function on `Fin 5` (`Fintype.card (Fin 5) ≠ 1`) that is self
implicate-dual and therefore satisfies both conditions (a) and (b) of
`selfImplicateDual_iff_of_isHypergraphHorn`. -/
theorem exists_nontrivial_selfImplicateDual_iff_witness_fin_five :
    ∃ h : Finset (Fin 5) → Bool,
      IsHypergraphHorn h ∧ Fintype.card (Fin 5) ≠ 1 ∧ implicateDual h = h ∧
        h ∅ = true ∧ h {3} = false ∧
        (∀ H₁ ∈ implicateSets h, ∀ H₂ ∈ implicateSets h, (H₁ ∩ H₂).card ≠ 1) ∧
        ∀ S : Finset (Fin 5),
          (∀ H₁ ∈ insert S (implicateSets h), ∀ H₂ ∈ insert S (implicateSets h),
            (H₁ ∩ H₂).card ≠ 1) →
          S ∈ implicateSets h := by
  let h : Finset (Fin 5) → Bool := evalHornCNF (circularCNF exSelfDualH)
  have hcond := (selfImplicateDual_iff_of_isHypergraphHorn ⟨exSelfDualH, rfl⟩ (by decide)).mp
    implicateDual_exSelfDualH
  refine ⟨h, ⟨exSelfDualH, rfl⟩, by decide, implicateDual_exSelfDualH, ?_, ?_, hcond.1, hcond.2⟩
  · rw [evalHornCNF_circularCNF_eq_true_iff, exSelfDualH_def]; decide
  · rw [evalHornCNF_circularCNF_eq_false_iff]
    exact ⟨{3, 4}, by rw [exSelfDualH_def]; decide, by decide⟩

end SelfImplicateDuality

/-! ### 3. Polynomial-Time Checking of `Γ^i ≤ Ψ` (`t-Q4-solution`) -/

section ImplicateDualMajorant

private abbrev idBV : List Bool → List Bool := id

private def privDecideImplicateDualMajorant (p : HornCNFPair) : Bool :=
  p.fst.isDefiniteBool && p.snd.isDefiniteBool &&
    (List.range p.fstClauses.length).all fun i ↦
      bvDisjoint (clauseHeadVec p.fst i) (algCoreVec p.snd (bvCompl (clauseBodyVec p.fst i)))

private lemma privDecideImplicateDualMajorant_eq_true_iff (p : HornCNFPair) :
    privDecideImplicateDualMajorant p = true ↔ p ∈ implicateDualMajorantLanguage := by
  rw [privDecideImplicateDualMajorant, Bool.and_eq_true, Bool.and_eq_true,
    FinHornCNF.isDefiniteBool_eq_true_iff, FinHornCNF.isDefiniteBool_eq_true_iff,
    List.all_eq_true, and_assoc, mem_implicateDualMajorantLanguage_iff]
  rcases p with ⟨n, cs₁, cs₂⟩
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hle :
      implicateDual (evalHornCNF (HornCNFPair.mk n cs₁ cs₂).snd.toFinset) ≤
          evalHornCNF (HornCNFPair.mk n cs₁ cs₂).fst.toFinset ↔
        ∀ c ∈ (⟨n, cs₁⟩ : FinHornCNF).toFinset,
          c.2 ∉ implicateCoreFun (evalHornCNF (⟨n, cs₂⟩ : FinHornCNF).toFinset) c.1ᶜ :=
    implicateDual_le_evalHornCNF_iff (⟨n, cs₁⟩ : FinHornCNF).toFinset
      (⟨n, cs₂⟩ : FinHornCNF).toFinset
  rw [hle, HornCNFPair.fst_def, HornCNFPair.snd_def]
  simp only [List.mem_range]
  have hcl : ∀ i (hi : i < cs₁.length),
      bvDisjoint (clauseHeadVec ⟨n, cs₁⟩ i)
          (algCoreVec ⟨n, cs₂⟩ (bvCompl (clauseBodyVec ⟨n, cs₁⟩ i))) = true ↔
        cs₁[i].2 ∉ implicateCoreFun (evalHornCNF (⟨n, cs₂⟩ : FinHornCNF).toFinset)
          cs₁[i].1ᶜ := fun i hi ↦ by
    rw [clauseHeadVec_eq_bitVec hi, clauseBodyVec_eq_bitVec hi, bvCompl_bitVec,
      algCoreVec_bitVec, bvDisjoint_bitVec, decide_eq_true_eq, Finset.disjoint_singleton_left,
      algCore_eq_implicateCoreFun]
  exact ⟨fun h c hc ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (FinHornCNF.mem_toFinset_iff.mp hc)
      exact (hcl i hi).mp (h i hi),
    fun h i hi ↦ (hcl i hi).mpr (h _ (FinHornCNF.mem_toFinset_iff.mpr (List.getElem_mem hi)))⟩

private lemma computableInPolyTime_privDecideImplicateDualMajorant :
    ComputableInPolyTime encodeHornCNFPair encodeBool privDecideImplicateDualMajorant := by
  have hfst := computableInPolyTime_hornCNFPair_fst
  have hsnd := computableInPolyTime_hornCNFPair_snd
  have hd1 := hfst.comp computableInPolyTime_cnfIsDefiniteBool
  have hd2 := hsnd.comp computableInPolyTime_cnfIsDefiniteBool
  have hbound := hfst.comp computableInPolyTime_cnfNumClauses
  have hfst1 := (computableInPolyTime_fst encodeHornCNFPair unaryUnit).comp hfst
  have hsnd1 := (computableInPolyTime_fst encodeHornCNFPair unaryUnit).comp hsnd
  have hi1 := computableInPolyTime_snd encodeHornCNFPair unaryUnit
  have hhead := (hfst1.prodMk hi1).comp computableInPolyTime_clauseHeadVec
  have hbody := (hfst1.prodMk hi1).comp computableInPolyTime_clauseBodyVec
  have hcore := (hsnd1.prodMk (hbody.comp computableInPolyTime_bvCompl)).comp
    computableInPolyTime_algCoreVec
  have hall := hbound.forall_lt ((hhead.prodMk hcore).comp computableInPolyTime_bvDisjoint)
  exact ((hd1.and hd2).and hall).of_eq fun p ↦ by simp [privDecideImplicateDualMajorant]

/-- **Implicate-dual majorant checking (`Γ^i ≤ Ψ`) is in $\mathrm{P}$ (`t-Q4-solution`)**. -/
theorem inP_implicateDualMajorantLanguage :
    InP encodeHornCNFPair implicateDualMajorantLanguage :=
  inP_iff.mpr ⟨privDecideImplicateDualMajorant,
    fun p ↦ (privDecideImplicateDualMajorant_eq_true_iff p).symm,
    computableInPolyTime_privDecideImplicateDualMajorant⟩

/-- **Implicate-dual majorant checking (`Γ^i ≤ Ψ`) restricted to pairs of definite Horn CNFs is
in $\mathrm{P}$ (`t-Q4-solution`)**. -/
theorem inP_implicateDualMajorantLanguage_definite :
    InP (encodeHornCNFPair ∘ Subtype.val)
      {p : {p : HornCNFPair //
          IsDefiniteHornCNF p.fst.toFinset ∧ IsDefiniteHornCNF p.snd.toFinset} |
        implicateDual (evalHornCNF p.1.snd.toFinset) ≤ evalHornCNF p.1.fst.toFinset} := by
  refine InP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨Subtype.val,
    (computableInPolyTime_id idBV).reencode fun _ ↦ rfl, fun p ↦ ?_⟩)
    inP_implicateDualMajorantLanguage
  exact ⟨fun h ↦ mem_implicateDualMajorantLanguage_iff.mpr ⟨p.2.1, p.2.2, h⟩,
    fun h ↦ (mem_implicateDualMajorantLanguage_iff.mp h).2.2⟩

/-- Non-vacuity witness for `implicateDualMajorantLanguage`: there exist definite Horn CNF pairs
`p₁ ∈ implicateDualMajorantLanguage` and `p₂ ∉ implicateDualMajorantLanguage`. -/
theorem exists_implicateDualMajorantLanguage_witness :
    ∃ p₁ p₂ : HornCNFPair,
      IsDefiniteHornCNF p₁.fst.toFinset ∧ IsDefiniteHornCNF p₁.snd.toFinset ∧
        p₁.fstClauses ≠ [] ∧ p₁.sndClauses ≠ [] ∧ p₁ ∈ implicateDualMajorantLanguage ∧
      IsDefiniteHornCNF p₂.fst.toFinset ∧ IsDefiniteHornCNF p₂.snd.toFinset ∧
        p₂.fstClauses ≠ [] ∧ p₂.sndClauses ≠ [] ∧ p₂ ∉ implicateDualMajorantLanguage := by
  let Φc : FinHornCNF := ⟨3, [({0}, 1), ({1}, 0)]⟩
  let Φa : FinHornCNF := ⟨3, [({2}, 0)]⟩
  let p₁ : HornCNFPair := ⟨3, Φc.clauses, Φc.clauses⟩
  let p₂ : HornCNFPair := ⟨3, Φa.clauses, Φc.clauses⟩
  have hcirc : Φc.toFinset = circularCNF ({{0, 1}} : Finset (Finset (Fin 3))) := by decide
  have hdefc : IsDefiniteHornCNF Φc.toFinset := FinHornCNF.isDefiniteBool_eq_true_iff.mp rfl
  have hdefa : IsDefiniteHornCNF Φa.toFinset := FinHornCNF.isDefiniteBool_eq_true_iff.mp rfl
  have hle1 : implicateDual (evalHornCNF Φc.toFinset) ≤ evalHornCNF Φc.toFinset := by
    rw [hcirc, implicateDual_circularCNF_le_iff]
    intro H₁ hH₁ H₂ hH₂; rw [Finset.mem_singleton] at hH₁ hH₂; subst hH₁; subst hH₂; decide
  refine ⟨p₁, p₂, hdefc, hdefc, by simp [p₁, Φc], by simp [p₁, Φc],
    mem_implicateDualMajorantLanguage_iff.mpr ⟨hdefc, hdefc, hle1⟩,
    hdefa, hdefc, by simp [p₂, Φa], by simp [p₂, Φc], ?_⟩
  rw [mem_implicateDualMajorantLanguage_iff]
  rintro ⟨-, -, hle⟩
  have h2_dual : implicateDual (evalHornCNF Φc.toFinset) ({2} : Finset (Fin 3)) = true := by
    rw [implicateDual_eq_true_iff, mem_complFamily_iff,
      show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide, hcirc]
    exact subset_implicateSets_circularCNF _ (Finset.mem_singleton_self _)
  exact absurd (mem_trueFinset_iff.mp
    ((le_iff_trueFinset_subset.mp hle) (mem_trueFinset_iff.mpr h2_dual))) (by decide)

end ImplicateDualMajorant

/-! ### 4. Self Implicate-Duality in $\mathrm{coNP}$ (`c-self-i-dual-co-NP`) -/

section SelfIDualCoNP

private def privEvalHornCNFVec (Φ : FinHornCNF) (xs : List Bool) : Bool :=
  (List.range Φ.clauses.length).all fun i ↦
    !(bvSubset (clauseBodyVec Φ i) xs) || bvSubset (clauseHeadVec Φ i) xs

private lemma privEvalHornCNFVec_bitVec (Φ : FinHornCNF) (S : Finset (Fin Φ.numVars)) :
    privEvalHornCNFVec Φ (bitVec Φ.numVars S) = evalHornCNF Φ.toFinset S := by
  rw [privEvalHornCNFVec, Bool.eq_iff_iff, List.all_eq_true, evalHornCNF_eq_true_iff]
  simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  have hcl : ∀ i (hi : i < Φ.clauses.length),
      (bvSubset (clauseBodyVec Φ i) (bitVec Φ.numVars S) ≠ true ∨
        bvSubset (clauseHeadVec Φ i) (bitVec Φ.numVars S) = true) ↔
        (Φ.clauses[i].1 ⊆ S → Φ.clauses[i].2 ∈ S) := fun i hi ↦ by
    rw [clauseBodyVec_eq_bitVec hi, clauseHeadVec_eq_bitVec hi, bvSubset_bitVec, bvSubset_bitVec]
    simp only [ne_eq, decide_eq_true_eq, Finset.singleton_subset_iff, imp_iff_not_or]
  exact ⟨fun h c hc ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (FinHornCNF.mem_toFinset_iff.mp hc)
      exact (hcl i hi).mp (h i hi),
    fun h i hi ↦ (hcl i hi).mpr (h _ (FinHornCNF.mem_toFinset_iff.mpr (List.getElem_mem hi)))⟩

private def privVerifySelfIDual (p : FinHornCNF × List Bool) : Bool :=
  p.1.isDefiniteBool &&
    (!(decide (p.2.length = p.1.numVars)) ||
      (bvEq (algCoreVec p.1 (bvCompl p.2)) (bvCompl p.2) == privEvalHornCNFVec p.1 p.2))

private lemma computableInPolyTime_privVerifySelfIDual :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF idBV)
      encodeBool privVerifySelfIDual := by
  let enc0 := encodeProdList encodeFinHornCNF idBV
  have hΦ := computableInPolyTime_fst encodeFinHornCNF idBV
  have hw := computableInPolyTime_snd encodeFinHornCNF idBV
  have hdef := hΦ.comp computableInPolyTime_cnfIsDefiniteBool
  have hlenEq := ((hw.comp (computableInPolyTime_length idBV)).prodMk
    (hΦ.comp computableInPolyTime_cnfNumVars)).comp computableInPolyTime_eq_unary
  have hcw := hw.comp computableInPolyTime_bvCompl
  have hcoreEq := (((hΦ.prodMk hcw).comp computableInPolyTime_algCoreVec).prodMk hcw).comp
    computableInPolyTime_bvEq
  have hΦ1 := (computableInPolyTime_fst enc0 unaryUnit).comp hΦ
  have hw1 := (computableInPolyTime_fst enc0 unaryUnit).comp hw
  have hi1 := computableInPolyTime_snd enc0 unaryUnit
  have hb := (hΦ1.prodMk hi1).comp computableInPolyTime_clauseBodyVec
  have hh := (hΦ1.prodMk hi1).comp computableInPolyTime_clauseHeadVec
  have hclause := ((hb.prodMk hw1).comp computableInPolyTime_bvSubset).not.or
    ((hh.prodMk hw1).comp computableInPolyTime_bvSubset)
  have heval : ComputableInPolyTime enc0 encodeBool (fun p ↦ privEvalHornCNFVec p.1 p.2) :=
    ((hΦ.comp computableInPolyTime_cnfNumClauses).forall_lt hclause).of_eq fun _ ↦ rfl
  exact (hdef.and (hlenEq.not.or (hcoreEq.beq_bool heval))).of_eq fun _ ↦ rfl

/-- **Self implicate-duality (`h = h^i`) for definite Horn CNFs belongs unconditionally to
$\mathrm{coNP}$ (`c-self-i-dual-co-NP`)**: verified directly via a polynomial-time checker for
counterexample subsets `S ⊆ Fin Φ.numVars` witnessing `h(S) ≠ (Sᶜ ∈ I(h))`. -/
theorem inCoNP_selfIDualLanguage :
    InCoNP encodeFinHornCNF selfIDualLanguage := by
  refine inCoNP_iff.mpr
    ⟨Polynomial.X, privVerifySelfIDual, computableInPolyTime_privVerifySelfIDual, fun Φ ↦ ?_⟩
  rw [mem_selfIDualLanguage_iff]
  have hlen_le : Φ.numVars ≤ (encodeFinHornCNF Φ).length := by
    rw [length_encodeFinHornCNF]; omega
  have hcheck_bitVec : ∀ S : Finset (Fin Φ.numVars),
      bvEq (algCoreVec Φ (bvCompl (bitVec Φ.numVars S))) (bvCompl (bitVec Φ.numVars S)) =
        implicateDual (evalHornCNF Φ.toFinset) S := fun S ↦ by
    rw [bvCompl_bitVec, algCoreVec_bitVec, bvEq_bitVec, Bool.eq_iff_iff, decide_eq_true_eq,
      algCore_eq_implicateCoreFun, ← mem_implicateSets_iff_implicateCoreFun_eq,
      ← mem_complFamily_iff, ← implicateDual_eq_true_iff]
  constructor
  · rintro ⟨hdef, hdual⟩ w _
    rw [privVerifySelfIDual, Bool.and_eq_true, FinHornCNF.isDefiniteBool_eq_true_iff]
    refine ⟨hdef, ?_⟩
    by_cases hw : w.length = Φ.numVars
    · have hw_bv : w = bitVec Φ.numVars (ofBitVec Φ.numVars w) :=
        (bitVec_ofBitVec_of_length hw).symm
      rw [Bool.or_eq_true, beq_iff_eq]
      exact Or.inr (by rw [hw_bv, hcheck_bitVec, privEvalHornCNFVec_bitVec, hdual])
    · simp [hw]
  · intro hall
    have h0 := hall [] (Nat.zero_le _)
    rw [privVerifySelfIDual, Bool.and_eq_true, FinHornCNF.isDefiniteBool_eq_true_iff] at h0
    refine ⟨h0.1, funext fun S ↦ ?_⟩
    have hS := hall (bitVec Φ.numVars S) (by
      simpa [Polynomial.eval_X, length_bitVec] using hlen_le)
    rw [privVerifySelfIDual, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq] at hS
    have hval := hS.2.resolve_left (by simp [length_bitVec])
    rwa [hcheck_bitVec, privEvalHornCNFVec_bitVec] at hval

/-- **Self implicate-duality (`h = h^i`) restricted to definite Horn CNFs belongs unconditionally
to $\mathrm{coNP}$ (`c-self-i-dual-co-NP`)**. -/
theorem inCoNP_selfIDualLanguage_definite :
    InCoNP (encodeFinHornCNF ∘ Subtype.val)
      {Φ : {Φ : FinHornCNF // IsDefiniteHornCNF Φ.toFinset} |
        implicateDual (evalHornCNF Φ.1.toFinset) = evalHornCNF Φ.1.toFinset} := by
  refine InCoNP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨Subtype.val,
    (computableInPolyTime_id idBV).reencode fun _ ↦ rfl, fun Φ ↦ ?_⟩)
    inCoNP_selfIDualLanguage
  exact ⟨fun h ↦ mem_selfIDualLanguage_iff.mpr ⟨Φ.2, h⟩,
    fun h ↦ (mem_selfIDualLanguage_iff.mp h).2⟩

/-- Non-vacuity witness for `selfIDualLanguage`: there exist definite Horn CNFs `Φ₁` in
`selfIDualLanguage` and `Φ₂` outside `selfIDualLanguage`. -/
theorem exists_selfIDualLanguage_witness :
    ∃ Φ₁ Φ₂ : FinHornCNF,
      Φ₁.clauses ≠ [] ∧ Φ₁ ∈ selfIDualLanguage ∧
      IsDefiniteHornCNF Φ₂.toFinset ∧ Φ₂.clauses ≠ [] ∧ Φ₂ ∉ selfIDualLanguage := by
  let Φ₁ : FinHornCNF := ⟨2, [({0}, 1), ({1}, 0)]⟩
  let Φ₂ : FinHornCNF := ⟨2, [({0}, 1)]⟩
  have hΦ₁ : Φ₁ ∈ selfIDualLanguage := by
    rw [mem_selfIDualLanguage_iff]
    refine ⟨FinHornCNF.isDefiniteBool_eq_true_iff.mp rfl, funext fun S ↦ ?_⟩
    rw [Bool.eq_iff_iff, implicateDual_eq_true_iff, mem_complFamily_iff,
      mem_implicateSets_iff_forall_true_card_sdiff_ne_one]
    simp only [mem_trueFinset_iff]
    exact (by decide : ∀ X : Finset (Fin 2),
      (∀ T : Finset (Fin 2), evalHornCNF Φ₁.toFinset T = true → (Xᶜ \ T).card ≠ 1) ↔
        evalHornCNF Φ₁.toFinset X = true) S
  refine ⟨Φ₁, Φ₂, by simp [Φ₁], hΦ₁, FinHornCNF.isDefiniteBool_eq_true_iff.mp rfl, by simp [Φ₂], ?_⟩
  rw [mem_selfIDualLanguage_iff]
  rintro ⟨-, hdual⟩
  have h2 : implicateDual (evalHornCNF Φ₂.toFinset) (∅ : Finset (Fin 2)) = false := by
    rw [implicateDual_eq_false_iff, mem_complFamily_iff,
      mem_implicateSets_iff_forall_true_card_sdiff_ne_one]
    push Not
    exact ⟨{1}, mem_trueFinset_iff.mpr (by decide), by decide⟩
  exact absurd (hdual ▸ (by decide : evalHornCNF Φ₂.toFinset (∅ : Finset (Fin 2)) = true))
    (by simp [h2])

end SelfIDualCoNP

end Papers.arxiv_2301_05461
