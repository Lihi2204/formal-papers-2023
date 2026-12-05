module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15985.LatticePaths
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
public import PaperLib.Combinatorics.DualEquivalence.Haiman
public import PaperLib.Combinatorics.Young.DominanceKostka
public import Mathlib.Data.Finset.Sort

/-!
# Odd-Peak Interleaving Bijections and Two-Row SYT Equivalence

Bijective lattice-path and Standard Young Tableau constructions for `arXiv:2307.15985`
(Section 7), building on `Papers.«arxiv-2307.15985».LatticePaths`:
- Odd-peak subset interleaving `oddPeakInSetEquiv` (`lem:convol_binom_type`) and its counting
  corollary `card_NLP_oddPeakInSet`.
- Odd-length last-step splitting `oddStepSplitEquiv` (`lem:convol_binom_type_odd`) and its
  counting corollary `card_NLP_odd_oddPeakInSet`.
- Standard Young tableaux to generalized Dyck path bijection `sytToNLPEquiv`
  (`rem:syt-nlp-bijection`), together with `sytRowDiff_eq_height`, `mem_sytDes_iff_isPeakAt`,
  `mem_sytDes_odd_iff_mem_oddPeakBlocks`, and `card_twoRow_syt_eq_card_NLP`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open Combinatorics (MotzkinStep MotzkinPath DyckPath RiordanPath)
open TauCeti (StandardYoungTableau YoungTableau standardCount)

/-! ## 4. Odd-peak subset interleaving and odd-length split (`lem:convol_binom_type*`) -/

theorem card_oddPeakBlocks_le_min {ℓ k r : ℕ} (hk : k ≤ ℓ) {P : NLP (2 * ℓ) k}
    (hP : ∀ j ∈ oddPeakBlocks P, j.1 < r) : (oddPeakBlocks P).card ≤ min k r := by
  refine le_min ?_ ?_
  · calc (oddPeakBlocks P).card
      _ ≤ (Finset.univ.filter fun t : Fin (2 * ℓ) ↦ P.1.step t = .down).card :=
          Finset.card_le_card_of_injOn (fun j : Fin (2 * ℓ / 2) ↦ ⟨2 * j.1 + 1, by omega⟩)
            (fun j hj ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((mem_oddPeakBlocks_iff P j).mp hj).2⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by
              have := congrArg (Fin.val : Fin (2 * ℓ) → ℕ) h; dsimp only at this; omega))
      _ = k := NLP.card_down_steps (n := 2 * ℓ) (k := k) (by omega) P
  · calc (oddPeakBlocks P).card
      _ ≤ (Finset.range r).card := Finset.card_le_card_of_injOn
          (Fin.val : Fin (2 * ℓ / 2) → ℕ)
          (fun j hj ↦ Finset.mem_range.mpr (hP j hj))
          (fun _ _ _ _ h ↦ Fin.ext h)
      _ = r := Finset.card_range r

private def blockToIdx {ℓ : ℕ} : Fin (2 * ℓ / 2) ↪ Fin ℓ :=
  ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) h)⟩

private def countComplBelow {ℓ : ℕ} (T₀ : Finset (Fin ℓ)) (q : ℕ) : ℕ :=
  (T₀ᶜ.filter fun j : Fin ℓ ↦ j.1 < q).card

private lemma countComplBelow_le {ℓ t : ℕ} {T₀ : Finset (Fin ℓ)} (hT₀ : T₀ᶜ.card = ℓ - t)
    (q : ℕ) : countComplBelow T₀ q ≤ ℓ - t :=
  hT₀ ▸ Finset.card_filter_le _ _

private lemma countComplBelow_self {ℓ t : ℕ} {T₀ : Finset (Fin ℓ)} (hT₀ : T₀ᶜ.card = ℓ - t) :
    countComplBelow T₀ ℓ = ℓ - t := by
  rw [countComplBelow, Finset.filter_true_of_mem (fun j _ ↦ j.isLt), hT₀]

private lemma countComplBelow_succ_mem {ℓ : ℕ} (T₀ : Finset (Fin ℓ)) {q : ℕ} (hq : q < ℓ)
    (hmem : (⟨q, hq⟩ : Fin ℓ) ∈ T₀) :
    countComplBelow T₀ (q + 1) = countComplBelow T₀ q := by
  rw [countComplBelow, countComplBelow]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_compl]
  exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj, by
    by_contra hge; exact hj ((Fin.ext (by dsimp only; omega) : j = ⟨q, hq⟩) ▸ hmem)⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨hj, by omega⟩⟩

private lemma countComplBelow_succ_notMem {ℓ : ℕ} (T₀ : Finset (Fin ℓ)) {q : ℕ} (hq : q < ℓ)
    (hnot : (⟨q, hq⟩ : Fin ℓ) ∉ T₀) :
    countComplBelow T₀ (q + 1) = countComplBelow T₀ q + 1 := by
  rw [countComplBelow, countComplBelow]
  have hdisj : insert (⟨q, hq⟩ : Fin ℓ) (T₀ᶜ.filter fun j : Fin ℓ ↦ j.1 < q) =
      T₀ᶜ.filter fun j : Fin ℓ ↦ j.1 < q + 1 := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_compl, Fin.ext_iff]
    constructor
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨hnot, by omega⟩
      · exact ⟨hj, by omega⟩
    · rintro ⟨hj, hlt⟩; by_cases hjq : j.1 = q <;> [exact Or.inl hjq; exact Or.inr ⟨hj, by omega⟩]
  rw [← hdisj, Finset.card_insert_of_notMem (by simp)]

private lemma orderIso_symm_val_eq_countComplBelow {ℓ t : ℕ} {T₀ : Finset (Fin ℓ)}
    (hT₀ : T₀ᶜ.card = ℓ - t) {q : ℕ} (hq : q < ℓ) (hnot : (⟨q, hq⟩ : Fin ℓ) ∉ T₀) :
    ((T₀ᶜ.orderIsoOfFin hT₀).symm ⟨⟨q, hq⟩, Finset.mem_compl.mpr hnot⟩).1 =
      countComplBelow T₀ q := by
  let e := T₀ᶜ.orderIsoOfFin hT₀
  let m := e.symm ⟨⟨q, hq⟩, Finset.mem_compl.mpr hnot⟩
  have hbij : (Finset.univ.filter fun m' : Fin (ℓ - t) ↦ m' < m).card =
      (T₀ᶜ.filter fun j : Fin ℓ ↦ j.1 < q).card := by
    refine Finset.card_bij (fun m' _ ↦ (e m').1)
      (fun m' hm' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
        have hlt : (e m').1 < (e m).1 := e.strictMono hm'
        have hem : (e m).1 = ⟨q, hq⟩ := congrArg Subtype.val (e.apply_symm_apply _)
        exact Finset.mem_filter.mpr ⟨(e m').2, by rw [hem] at hlt; exact hlt⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_compl] at hj
        refine ⟨e.symm ⟨j, Finset.mem_compl.mpr hj.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [← e.strictMono.lt_iff_lt, e.apply_symm_apply, e.apply_symm_apply]; exact hj.2)
  have hcard : (Finset.univ.filter fun m' : Fin (ℓ - t) ↦ m' < m).card = m.1 := by
    trans (Finset.range m.1).card
    · refine Finset.card_bij (fun m' _ ↦ m'.1)
        (fun m' hm' ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm').2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    · exact Finset.card_range m.1
  rw [← hcard, hbij, countComplBelow]

private def interleaveWords {ℓ t : ℕ} (T₀ : Finset (Fin ℓ)) (hT₀ : T₀ᶜ.card = ℓ - t)
    (wQ : Fin (2 * (ℓ - t)) → MotzkinStep) : Fin (2 * ℓ) → MotzkinStep :=
  fun i ↦
    let j : Fin ℓ := ⟨i.1 / 2, by omega⟩
    if hj : j ∈ T₀ then
      if i.1 % 2 = 0 then .up else .down
    else
      let m := (T₀ᶜ.orderIsoOfFin hT₀).symm ⟨j, Finset.mem_compl.mpr hj⟩
      if i.1 % 2 = 0 then wQ ⟨2 * m.1, by omega⟩ else wQ ⟨2 * m.1 + 1, by omega⟩

private def extractWord {ℓ t : ℕ} (T₀ : Finset (Fin ℓ)) (hT₀ : T₀ᶜ.card = ℓ - t)
    (wP : Fin (2 * ℓ) → MotzkinStep) : Fin (2 * (ℓ - t)) → MotzkinStep :=
  fun i ↦
    let m : Fin (ℓ - t) := ⟨i.1 / 2, by omega⟩
    let j := (T₀ᶜ.orderIsoOfFin hT₀ m).1
    if i.1 % 2 = 0 then wP ⟨2 * j.1, by omega⟩ else wP ⟨2 * j.1 + 1, by omega⟩

private lemma interleaveWords_of_mem {ℓ t : ℕ} (T₀ : Finset (Fin ℓ)) (hT₀ : T₀ᶜ.card = ℓ - t)
    (wQ : Fin (2 * (ℓ - t)) → MotzkinStep) {q b : ℕ} (hq : q < ℓ) (hb : b < 2)
    (hj : (⟨q, hq⟩ : Fin ℓ) ∈ T₀) :
    interleaveWords T₀ hT₀ wQ ⟨2 * q + b, by omega⟩ = if b = 0 then .up else .down := by
  have hdiv : (⟨(2 * q + b) / 2, by omega⟩ : Fin ℓ) = ⟨q, hq⟩ := Fin.ext (by dsimp only; omega)
  have hmod : (2 * q + b) % 2 = 0 ↔ b = 0 := by omega
  rw [interleaveWords]; dsimp only
  simp only [hdiv ▸ hj, ↓reduceDIte, hmod]

private lemma interleaveWords_of_notMem {ℓ t : ℕ} (T₀ : Finset (Fin ℓ)) (hT₀ : T₀ᶜ.card = ℓ - t)
    (wQ : Fin (2 * (ℓ - t)) → MotzkinStep) {q b : ℕ} (hq : q < ℓ) (hb : b < 2)
    (hj : (⟨q, hq⟩ : Fin ℓ) ∉ T₀) :
    interleaveWords T₀ hT₀ wQ ⟨2 * q + b, by omega⟩ =
      wQ ⟨2 * ((T₀ᶜ.orderIsoOfFin hT₀).symm ⟨⟨q, hq⟩, Finset.mem_compl.mpr hj⟩).1 + b,
        by omega⟩ := by
  have hdiv : (⟨(2 * q + b) / 2, by omega⟩ : Fin ℓ) = ⟨q, hq⟩ := Fin.ext (by dsimp only; omega)
  have hnot : (⟨(2 * q + b) / 2, by omega⟩ : Fin ℓ) ∉ T₀ := by rw [hdiv]; exact hj
  rw [interleaveWords]; dsimp only
  simp only [hnot, ↓reduceDIte]
  have hsub : (⟨⟨(2 * q + b) / 2, by omega⟩, Finset.mem_compl.mpr hnot⟩ : { x // x ∈ T₀ᶜ }) =
      ⟨⟨q, hq⟩, Finset.mem_compl.mpr hj⟩ := Subtype.ext hdiv
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [show (2 * q + 0) % 2 = 0 by omega, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp only; rw [hsub]; omega)
  · simp only [show (2 * q + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp only; rw [hsub])

private lemma extractWord_apply {ℓ t : ℕ} (T₀ : Finset (Fin ℓ)) (hT₀ : T₀ᶜ.card = ℓ - t)
    (wP : Fin (2 * ℓ) → MotzkinStep) {m b : ℕ} (hm : m < ℓ - t) (hb : b < 2) :
    extractWord T₀ hT₀ wP ⟨2 * m + b, by omega⟩ =
      wP ⟨2 * (T₀ᶜ.orderIsoOfFin hT₀ ⟨m, hm⟩).1.1 + b, by omega⟩ := by
  have hdiv : (⟨(2 * m + b) / 2, by omega⟩ : Fin (ℓ - t)) = ⟨m, hm⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [extractWord]; dsimp only
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [show (2 * m + 0) % 2 = 0 by omega, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp only; rw [hdiv]; omega)
  · simp only [show (2 * m + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp only; rw [hdiv])

private lemma uhdHeight_interleaveWords_even {ℓ t : ℕ} (T₀ : Finset (Fin ℓ))
    (hT₀ : T₀ᶜ.card = ℓ - t) (wQ : Fin (2 * (ℓ - t)) → MotzkinStep) (q : ℕ) (hq : q ≤ ℓ) :
    uhdHeight (interleaveWords T₀ hT₀ wQ) ⟨2 * q, by omega⟩ =
      uhdHeight wQ ⟨2 * countComplBelow T₀ q, by
        have := countComplBelow_le hT₀ q; omega⟩ := by
  induction q with
  | zero => simp [countComplBelow]
  | succ q ih =>
    rw [show (⟨2 * (q + 1), by omega⟩ : Fin (2 * ℓ + 1)) = ⟨2 * q + 2, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      uhdHeight_nat_add_two (interleaveWords T₀ hT₀ wQ) (k := 2 * q) (by omega), ih (by omega)]
    let j : Fin ℓ := ⟨q, by omega⟩
    by_cases hj : j ∈ T₀
    · have hc := countComplBelow_succ_mem T₀ (by omega) hj
      rw [show (⟨2 * q, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * q + 0, by omega⟩ from rfl,
        interleaveWords_of_mem T₀ hT₀ wQ (by omega) (by omega) hj,
        interleaveWords_of_mem T₀ hT₀ wQ (by omega) (by omega) hj,
        show (⟨2 * countComplBelow T₀ (q + 1), by
          have := countComplBelow_le hT₀ (q + 1); omega⟩ : Fin (2 * (ℓ - t) + 1)) =
          ⟨2 * countComplBelow T₀ q, by have := countComplBelow_le hT₀ q; omega⟩ from
          Fin.ext (by dsimp only; rw [hc])]
      simp
    · have hc := countComplBelow_succ_notMem T₀ (by omega) hj
      have hm := orderIso_symm_val_eq_countComplBelow hT₀ (by omega) hj
      set c := countComplBelow T₀ q
      have hclt : c < ℓ - t := by
        have := ((T₀ᶜ.orderIsoOfFin hT₀).symm ⟨j, Finset.mem_compl.mpr hj⟩).isLt; omega
      have h1 : interleaveWords T₀ hT₀ wQ ⟨2 * q, by omega⟩ = wQ ⟨2 * c, by omega⟩ := by
        rw [show (⟨2 * q, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * q + 0, by omega⟩ from rfl,
          interleaveWords_of_notMem T₀ hT₀ wQ (by omega) (by omega) hj]
        congr 1; exact Fin.ext (by dsimp only; rw [hm]; omega)
      have h2 : interleaveWords T₀ hT₀ wQ ⟨2 * q + 1, by omega⟩ = wQ ⟨2 * c + 1, by omega⟩ := by
        rw [interleaveWords_of_notMem T₀ hT₀ wQ (by omega) (by omega) hj]
        congr 1; exact Fin.ext (by dsimp only; omega)
      have hgoal : uhdHeight wQ ⟨2 * countComplBelow T₀ (q + 1), by
          have := countComplBelow_le hT₀ (q + 1); omega⟩ =
          uhdHeight wQ ⟨2 * c + 2, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [h1, h2, hgoal, uhdHeight_nat_add_two wQ (k := 2 * c) (by omega)]

private lemma uhdEndHeight_interleaveWords {ℓ t : ℕ} (T₀ : Finset (Fin ℓ))
    (hT₀ : T₀ᶜ.card = ℓ - t) (wQ : Fin (2 * (ℓ - t)) → MotzkinStep) :
    uhdEndHeight (interleaveWords T₀ hT₀ wQ) = uhdEndHeight wQ := by
  have hev := uhdHeight_interleaveWords_even T₀ hT₀ wQ ℓ le_rfl
  have h1 : (⟨2 * ℓ, by omega⟩ : Fin (2 * ℓ + 1)) = Fin.last (2 * ℓ) := rfl
  have h2 : (⟨2 * countComplBelow T₀ ℓ, by have := countComplBelow_le hT₀ ℓ; omega⟩ :
      Fin (2 * (ℓ - t) + 1)) = Fin.last (2 * (ℓ - t)) :=
    Fin.ext (by dsimp only; simp [countComplBelow_self hT₀])
  rw [h1, h2, uhdHeight_last, uhdHeight_last] at hev; exact hev

private lemma interleaveWords_extractWord {ℓ t : ℕ} (T₀ : Finset (Fin ℓ))
    (hT₀ : T₀ᶜ.card = ℓ - t) (wP : Fin (2 * ℓ) → MotzkinStep)
    (hpeak : ∀ j ∈ T₀, wP ⟨2 * j.1, by omega⟩ = .up ∧ wP ⟨2 * j.1 + 1, by omega⟩ = .down) :
    interleaveWords T₀ hT₀ (extractWord T₀ hT₀ wP) = wP := by
  ext i
  have hq : i.1 / 2 < ℓ := by omega
  let j : Fin ℓ := ⟨i.1 / 2, hq⟩
  rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
  · have hi : i = ⟨2 * j.1 + 0, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
    rw [hi]; by_cases hj : j ∈ T₀
    · rw [interleaveWords_of_mem T₀ hT₀ _ hq (by omega) hj]; exact (hpeak j hj).1.symm
    · set m := (T₀ᶜ.orderIsoOfFin hT₀).symm ⟨j, Finset.mem_compl.mpr hj⟩
      have he : (T₀ᶜ.orderIsoOfFin hT₀ ⟨m.1, m.isLt⟩).1 = j := congrArg Subtype.val
        ((T₀ᶜ.orderIsoOfFin hT₀).apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩)
      rw [interleaveWords_of_notMem T₀ hT₀ _ hq (by omega) hj,
        show (⟨2 * m.1 + 0, by omega⟩ : Fin (2 * (ℓ - t))) = ⟨2 * m.1 + 0, by omega⟩ from rfl,
        extractWord_apply T₀ hT₀ wP m.isLt (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [he])
  · have hi : i = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
    rw [hi]; by_cases hj : j ∈ T₀
    · rw [interleaveWords_of_mem T₀ hT₀ _ hq (by omega) hj]; exact (hpeak j hj).2.symm
    · set m := (T₀ᶜ.orderIsoOfFin hT₀).symm ⟨j, Finset.mem_compl.mpr hj⟩
      have he : (T₀ᶜ.orderIsoOfFin hT₀ ⟨m.1, m.isLt⟩).1 = j := congrArg Subtype.val
        ((T₀ᶜ.orderIsoOfFin hT₀).apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩)
      rw [interleaveWords_of_notMem T₀ hT₀ _ hq (by omega) hj,
        extractWord_apply T₀ hT₀ wP m.isLt (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [he])

private lemma extractWord_interleaveWords {ℓ t : ℕ} (T₀ : Finset (Fin ℓ))
    (hT₀ : T₀ᶜ.card = ℓ - t) (wQ : Fin (2 * (ℓ - t)) → MotzkinStep) :
    extractWord T₀ hT₀ (interleaveWords T₀ hT₀ wQ) = wQ := by
  ext i
  have hm : i.1 / 2 < ℓ - t := by omega
  let m : Fin (ℓ - t) := ⟨i.1 / 2, hm⟩
  set j := (T₀ᶜ.orderIsoOfFin hT₀ m).1
  have hjnot : j ∉ T₀ := Finset.mem_compl.mp (T₀ᶜ.orderIsoOfFin hT₀ m).2
  have hsymm : (T₀ᶜ.orderIsoOfFin hT₀).symm ⟨⟨j.1, j.isLt⟩, Finset.mem_compl.mpr hjnot⟩ = m :=
    (T₀ᶜ.orderIsoOfFin hT₀).symm_apply_apply m
  rcases Nat.mod_two_eq_zero_or_one i.1 with hmod | hmod
  · have hi : i = ⟨2 * m.1 + 0, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
    rw [hi, extractWord_apply T₀ hT₀ _ hm (by omega),
      interleaveWords_of_notMem T₀ hT₀ wQ j.isLt (by omega) hjnot]
    congr 1; exact Fin.ext (by dsimp only; rw [hsymm])
  · have hi : i = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
    rw [hi, extractWord_apply T₀ hT₀ _ hm (by omega),
      interleaveWords_of_notMem T₀ hT₀ wQ j.isLt (by omega) hjnot]
    congr 1; exact Fin.ext (by dsimp only; rw [hsymm])

private lemma mem_oddPeakBlocks_interleaveWords_iff {ℓ t mP mQ : ℕ} (T₀ : Finset (Fin ℓ))
    (hT₀ : T₀ᶜ.card = ℓ - t) {P : DyckPath (2 * ℓ) 0 mP}
    {Q : DyckPath (2 * (ℓ - t)) 0 mQ} (hQno : oddPeakBlocks Q = ∅)
    (hstep : P.1.step = interleaveWords T₀ hT₀ Q.1.step) (j : Fin (2 * ℓ / 2)) :
    j ∈ oddPeakBlocks P ↔ (⟨j.1, by omega⟩ : Fin ℓ) ∈ T₀ := by
  have hjlt : j.1 < ℓ := by omega
  rw [mem_oddPeakBlocks_iff, hstep]
  by_cases hj : (⟨j.1, hjlt⟩ : Fin ℓ) ∈ T₀
  · simp only [hj, iff_true]
    exact ⟨by simpa using interleaveWords_of_mem T₀ hT₀ Q.1.step hjlt (b := 0) (by omega) hj,
      by simpa using interleaveWords_of_mem T₀ hT₀ Q.1.step hjlt (b := 1) (by omega) hj⟩
  · simp only [hj, iff_false]; rintro ⟨h1, h2⟩
    have h1' := interleaveWords_of_notMem T₀ hT₀ Q.1.step hjlt (b := 0) (by omega) hj
    have h2' := interleaveWords_of_notMem T₀ hT₀ Q.1.step hjlt (b := 1) (by omega) hj
    rw [show (⟨2 * j.1, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * j.1 + 0, by omega⟩ from rfl, h1'] at h1
    rw [h2'] at h2
    set m := (T₀ᶜ.orderIsoOfFin hT₀).symm ⟨⟨j.1, hjlt⟩, Finset.mem_compl.mpr hj⟩
    have hm : (⟨m.1, by omega⟩ : Fin (2 * (ℓ - t) / 2)) ∈ oddPeakBlocks Q :=
      (mem_oddPeakBlocks_iff Q _).mpr ⟨by simpa using h1, h2⟩
    rw [hQno] at hm; exact Finset.notMem_empty _ hm

private lemma oddPeakBlocks_peak_pair {ℓ k : ℕ} (P : NLP (2 * ℓ) k) :
    ∀ j ∈ (oddPeakBlocks P).map blockToIdx,
      P.1.step ⟨2 * j.1, by omega⟩ = .up ∧ P.1.step ⟨2 * j.1 + 1, by omega⟩ = .down := by
  intro j hj; rcases Finset.mem_map.mp hj with ⟨j', hj', hjj'⟩
  have hv : j'.1 = j.1 := congrArg (Fin.val : Fin ℓ → ℕ) hjj'
  have hp := (mem_oddPeakBlocks_iff P j').mp hj'
  refine ⟨?_, ?_⟩
  · rw [← hp.1]; congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [← hp.2]; congr 1; exact Fin.ext (by dsimp only; omega)

private def oddPeakExtract {ℓ k r : ℕ} (hk : k ≤ ℓ)
    (P : { P : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks P, j.1 < r }) :
    Σ t : Fin (min k r + 1),
      { T : Finset (Fin r) // T.card = t.1 } ×
        { Q : NLP (2 * (ℓ - t.1)) (k - t.1) // oddPeakBlocks Q = ∅ } :=
  let T₀ : Finset (Fin ℓ) := (oddPeakBlocks P.1).map blockToIdx
  let t : Fin (min k r + 1) :=
    ⟨T₀.card, by rw [Finset.card_map]; exact Nat.lt_succ_of_le (card_oddPeakBlocks_le_min hk P.2)⟩
  let T : Finset (Fin r) := (oddPeakBlocks P.1).attach.map
    ⟨fun j : { x : Fin (2 * ℓ / 2) // x ∈ oddPeakBlocks P.1 } ↦ ⟨j.1.1, P.2 j.1 j.2⟩,
      fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))⟩
  have hT : T.card = t.1 := by simp [T, t, T₀]
  have hT₀c : T₀ᶜ.card = ℓ - t.1 := by rw [Finset.card_compl, Fintype.card_fin]
  let wQ := extractWord T₀ hT₀c P.1.1.step
  have hback := interleaveWords_extractWord T₀ hT₀c P.1.1.step (oddPeakBlocks_peak_pair P.1)
  have hQ_even : ∀ m : Fin (ℓ - t.1),
      uhdHeight wQ ⟨2 * m.1, by omega⟩ =
        uhdHeight P.1.1.step ⟨2 * (T₀ᶜ.orderIsoOfFin hT₀c m).1.1, by omega⟩ := fun m ↦ by
    let j := (T₀ᶜ.orderIsoOfFin hT₀c m).1
    have hjnot : j ∉ T₀ := Finset.mem_compl.mp (T₀ᶜ.orderIsoOfFin hT₀c m).2
    have hm_eq := orderIso_symm_val_eq_countComplBelow hT₀c j.isLt hjnot
    have hev := uhdHeight_interleaveWords_even T₀ hT₀c wQ j.1 j.isLt.le
    rw [hback] at hev; rw [hev]; congr 1; apply Fin.ext; dsimp only
    rw [← hm_eq]; congr 2; exact ((T₀ᶜ.orderIsoOfFin hT₀c).symm_apply_apply m).symm
  have hnn : ∀ s : Fin (2 * (ℓ - t.1) + 1), 0 ≤ (0 : ℤ) + uhdHeight wQ s := fun s ↦ by
    rw [zero_add]; rcases Nat.even_or_odd' s.1 with ⟨m, hm | hm⟩
    · by_cases hmℓ : m < ℓ - t.1
      · rw [show s = ⟨2 * m, by omega⟩ from Fin.ext (by dsimp only; omega), hQ_even ⟨m, hmℓ⟩]
        have hh := motzkinPath_intCast_height P.1.1
          ⟨2 * (T₀ᶜ.orderIsoOfFin hT₀c ⟨m, hmℓ⟩).1.1, by omega⟩
        simp only [Nat.cast_zero, zero_add] at hh; omega
      · rw [show s = Fin.last (2 * (ℓ - t.1)) from Fin.ext (by simp; omega), uhdHeight_last,
          ← uhdEndHeight_interleaveWords T₀ hT₀c wQ, hback]
        have he := motzkinPath_intCast_end P.1.1; omega
    · let m' : Fin (ℓ - t.1) := ⟨m, by omega⟩
      let j := (T₀ᶜ.orderIsoOfFin hT₀c m').1
      rw [show s = ⟨2 * m + 1, by omega⟩ from Fin.ext (by dsimp only; omega),
        uhdHeight_nat_succ wQ (by omega), hQ_even m',
        show wQ ⟨2 * m, by omega⟩ = P.1.1.step ⟨2 * j.1, by omega⟩ from by
          simpa [j, wQ] using extractWord_apply T₀ hT₀c P.1.1.step m'.isLt (b := 0) (by omega),
        ← uhdHeight_nat_succ P.1.1.step (by omega)]
      have hh := motzkinPath_intCast_height P.1.1 ⟨2 * j.1 + 1, by omega⟩
      dsimp only [j] at hh; simp only [Nat.cast_zero, zero_add] at hh; omega
  have hend : (0 : ℤ) + uhdEndHeight wQ = (2 * (ℓ - t.1) - 2 * (k - t.1) : ℕ) := by
    rw [← uhdEndHeight_interleaveWords T₀ hT₀c wQ, hback]
    have he := motzkinPath_intCast_end P.1.1
    have ht_le_k : t.1 ≤ k :=
      Nat.le_of_lt_succ (t.isLt.trans_le (Nat.succ_le_succ (min_le_left k r)))
    omega
  have hdyck : (motzkinPathOfWord 0 (2 * (ℓ - t.1) - 2 * (k - t.1)) wQ hnn hend).IsDyck := by
    rw [MotzkinPath.isDyck_iff, motzkinPathOfWord_step]
    intro i; simp only [wQ, extractWord]; split_ifs <;> exact P.1.2 _
  ⟨t, ⟨T, hT⟩, ⟨⟨motzkinPathOfWord 0 (2 * (ℓ - t.1) - 2 * (k - t.1)) wQ hnn hend, hdyck⟩, by
    rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
    rw [mem_oddPeakBlocks_iff, motzkinPathOfWord_step] at hm
    let m' : Fin (ℓ - t.1) := ⟨m.1, by omega⟩
    let j := (T₀ᶜ.orderIsoOfFin hT₀c m').1
    have hjnot : j ∉ T₀ := Finset.mem_compl.mp (T₀ᶜ.orderIsoOfFin hT₀c m').2
    have h1 := extractWord_apply T₀ hT₀c P.1.1.step m'.isLt (b := 0) (by omega)
    have h2 := extractWord_apply T₀ hT₀c P.1.1.step m'.isLt (b := 1) (by omega)
    have hm1 : wQ ⟨2 * m'.1 + 0, by omega⟩ = .up := hm.1
    have hm2 : wQ ⟨2 * m'.1 + 1, by omega⟩ = .down := hm.2
    rw [show wQ = extractWord T₀ hT₀c P.1.1.step from rfl, h1] at hm1
    rw [show wQ = extractWord T₀ hT₀c P.1.1.step from rfl, h2] at hm2
    exact hjnot (Finset.mem_map.mpr ⟨⟨j.1, by omega⟩,
      (mem_oddPeakBlocks_iff P.1 _).mpr ⟨by simpa [j] using hm1, hm2⟩, Fin.ext rfl⟩)⟩⟩

private def oddPeakInterleave {ℓ k r : ℕ} (hk : k ≤ ℓ) (hr : r ≤ ℓ)
    (x : Σ t : Fin (min k r + 1),
      { T : Finset (Fin r) // T.card = t.1 } ×
        { Q : NLP (2 * (ℓ - t.1)) (k - t.1) // oddPeakBlocks Q = ∅ }) :
    { P : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks P, j.1 < r } :=
  let t := x.1; let T := x.2.1.1; let hT := x.2.1.2; let Q := x.2.2.1; let hQno := x.2.2.2
  let T₀ : Finset (Fin ℓ) := T.map (Fin.castLEEmb hr)
  have hT₀card : T₀.card = t.1 := by rw [Finset.card_map]; exact hT
  have hT₀c : T₀ᶜ.card = ℓ - t.1 := by rw [Finset.card_compl, Fintype.card_fin, hT₀card]
  let wP := interleaveWords T₀ hT₀c Q.1.step
  have hnn : ∀ s : Fin (2 * ℓ + 1), 0 ≤ (0 : ℤ) + uhdHeight wP s := fun s ↦ by
    rw [zero_add]; rcases Nat.even_or_odd' s.1 with ⟨q, hq | hq⟩
    · rw [show s = ⟨2 * q, by omega⟩ from Fin.ext (by dsimp only; omega),
        uhdHeight_interleaveWords_even T₀ hT₀c Q.1.step q (by omega)]
      have hh := motzkinPath_intCast_height Q.1 ⟨2 * countComplBelow T₀ q, by
        have := countComplBelow_le hT₀c q; omega⟩
      simp only [Nat.cast_zero, zero_add] at hh; omega
    · let j : Fin ℓ := ⟨q, by omega⟩
      rw [show s = ⟨2 * q + 1, by omega⟩ from Fin.ext (by dsimp only; omega),
        uhdHeight_nat_succ wP (by omega),
        uhdHeight_interleaveWords_even T₀ hT₀c Q.1.step q (by omega)]
      by_cases hj : j ∈ T₀
      · dsimp only [wP]
        rw [show (⟨2 * q, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * q + 0, by omega⟩ from rfl,
          interleaveWords_of_mem T₀ hT₀c Q.1.step (by omega) (by omega) hj]
        have hh := motzkinPath_intCast_height Q.1 ⟨2 * countComplBelow T₀ q, by
          have := countComplBelow_le hT₀c q; omega⟩
        simp only [Nat.cast_zero, zero_add] at hh; simp; omega
      · have hm := orderIso_symm_val_eq_countComplBelow hT₀c (by omega) hj
        set c := countComplBelow T₀ q
        have hclt : c < ℓ - t.1 := by
          have := ((T₀ᶜ.orderIsoOfFin hT₀c).symm ⟨j, Finset.mem_compl.mpr hj⟩).isLt; omega
        have h1 : wP ⟨2 * q, by omega⟩ = Q.1.step ⟨2 * c, by omega⟩ := by
          dsimp only [wP]
          rw [show (⟨2 * q, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * q + 0, by omega⟩ from rfl,
            interleaveWords_of_notMem T₀ hT₀c Q.1.step (by omega) (by omega) hj]
          congr 1; exact Fin.ext (by dsimp only; rw [hm]; omega)
        have hheq : uhdHeight Q.1.step ⟨2 * countComplBelow T₀ q, by
            have := countComplBelow_le hT₀c q; omega⟩ = uhdHeight Q.1.step ⟨2 * c, by omega⟩ :=
          rfl
        rw [hheq, h1, ← uhdHeight_nat_succ Q.1.step (by omega)]
        have hh := motzkinPath_intCast_height Q.1 ⟨2 * c + 1, by omega⟩
        simp only [Nat.cast_zero, zero_add] at hh; omega
  have hend : (0 : ℤ) + uhdEndHeight wP = (2 * ℓ - 2 * k : ℕ) := by
    dsimp only [wP]; rw [uhdEndHeight_interleaveWords]
    have he := motzkinPath_intCast_end Q.1
    have ht_le_k : t.1 ≤ k :=
      Nat.le_of_lt_succ (t.isLt.trans_le (Nat.succ_le_succ (min_le_left k r)))
    omega
  have hdyck : (motzkinPathOfWord 0 (2 * ℓ - 2 * k) wP hnn hend).IsDyck := by
    rw [MotzkinPath.isDyck_iff, motzkinPathOfWord_step]
    intro i; simp only [wP, interleaveWords]; split_ifs <;> first | exact by decide | exact Q.2 _
  ⟨⟨motzkinPathOfWord 0 (2 * ℓ - 2 * k) wP hnn hend, hdyck⟩, fun j hj ↦ by
    have hmem := (mem_oddPeakBlocks_interleaveWords_iff T₀ hT₀c hQno
      (motzkinPathOfWord_step 0 (2 * ℓ - 2 * k) wP hnn hend) j).mp hj
    rcases Finset.mem_map.mp hmem with ⟨a, _, haj⟩
    have hval := congrArg (Fin.val : Fin ℓ → ℕ) haj
    change a.1 = j.1 at hval; omega⟩

private lemma oddPeakInSet_sigma_eq {ℓ k r : ℕ} {t₁ t₂ : Fin (min k r + 1)} (ht : t₁ = t₂)
    {T₁ : { T : Finset (Fin r) // T.card = t₁.1 }}
    {T₂ : { T : Finset (Fin r) // T.card = t₂.1 }} (hT : T₁.1 = T₂.1)
    {Q₁ : { Q : NLP (2 * (ℓ - t₁.1)) (k - t₁.1) // oddPeakBlocks Q = ∅ }}
    {Q₂ : { Q : NLP (2 * (ℓ - t₂.1)) (k - t₂.1) // oddPeakBlocks Q = ∅ }}
    (hQ : ∀ i : Fin (2 * (ℓ - t₁.1)),
      Q₁.1.1.step i = Q₂.1.1.step (Fin.cast (by rw [ht]) i)) :
    (⟨t₁, T₁, Q₁⟩ : Σ t : Fin (min k r + 1),
      { T : Finset (Fin r) // T.card = t.1 } ×
        { Q : NLP (2 * (ℓ - t.1)) (k - t.1) // oddPeakBlocks Q = ∅ }) = ⟨t₂, T₂, Q₂⟩ := by
  subst ht; congr 1
  exact Prod.ext (Subtype.ext hT)
    (Subtype.ext (Subtype.ext (MotzkinPath.step_injective (funext hQ))))

/-- **Odd-peak subset interleaving bijection** (combinatorial core of `lem:convol_binom_type`). -/
def oddPeakInSetEquiv (ℓ k r : ℕ) (hk : k ≤ ℓ) (hr : r ≤ ℓ) :
    { P : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks P, j.1 < r } ≃
      Σ t : Fin (min k r + 1),
        { T : Finset (Fin r) // T.card = t.1 } ×
          { Q : NLP (2 * (ℓ - t.1)) (k - t.1) // oddPeakBlocks Q = ∅ } where
  toFun := oddPeakExtract hk
  invFun := oddPeakInterleave hk hr
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
    dsimp [oddPeakInterleave, oddPeakExtract]; rw [motzkinPathOfWord_step]
    set T₀ : Finset (Fin ℓ) := (oddPeakBlocks P.1).map blockToIdx
    set t : Fin (min k r + 1) :=
      ⟨T₀.card, by rw [Finset.card_map]; exact Nat.lt_succ_of_le (card_oddPeakBlocks_le_min hk P.2)⟩
    let T : Finset (Fin r) := (oddPeakBlocks P.1).attach.map
      ⟨fun j : { x : Fin (2 * ℓ / 2) // x ∈ oddPeakBlocks P.1 } ↦ ⟨j.1.1, P.2 j.1 j.2⟩,
        fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))⟩
    have hTeq : T.map (Fin.castLEEmb hr) = T₀ := by
      ext j
      simp only [T, T₀, blockToIdx, Finset.mem_map, Finset.mem_attach, true_and,
        Fin.castLEEmb_apply, Fin.ext_iff, Subtype.exists]
      constructor
      · rintro ⟨a, ⟨b, hb, hab⟩, haj⟩
        exact ⟨b, hb, hab.trans haj⟩
      · rintro ⟨b, hb, hbj⟩
        exact ⟨⟨b.1, P.2 b hb⟩, ⟨b, hb, rfl⟩, hbj⟩
    have h1 : ∀ (S : Finset (Fin ℓ)) (_ : S = T₀)
        (hT₀c : Sᶜ.card = ℓ - t.1) (hT₀c' : T₀ᶜ.card = ℓ - t.1)
        (wQ : Fin (2 * (ℓ - t.1)) → MotzkinStep),
        (∀ i, wQ i = extractWord T₀ hT₀c' P.1.1.step i) →
        interleaveWords S hT₀c wQ = P.1.1.step := by
      intro S hS hT₀c hT₀c' wQ hwQ; subst hS
      rw [show wQ = extractWord T₀ hT₀c' P.1.1.step from funext hwQ]
      exact interleaveWords_extractWord T₀ hT₀c' P.1.1.step (oddPeakBlocks_peak_pair P.1)
    exact h1 (T.map (Fin.castLEEmb hr)) hTeq _
      (by rw [Finset.card_compl, Fintype.card_fin]) _
      (fun i ↦ congrFun (motzkinPathOfWord_step _ _ _ _ _) i)
  right_inv x := by
    rcases x with ⟨t, ⟨T, hT⟩, ⟨Q, hQno⟩⟩
    set P := oddPeakInterleave hk hr ⟨t, ⟨T, hT⟩, ⟨Q, hQno⟩⟩
    set res := oddPeakExtract hk P
    have hPstep : P.1.1.step = interleaveWords (T.map (Fin.castLEEmb hr))
        (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, hT]) Q.1.step := by
      simp [P, oddPeakInterleave, motzkinPathOfWord_step]
    have hT₀_eq : (oddPeakBlocks P.1).map blockToIdx = T.map (Fin.castLEEmb hr) := by
      ext j; simp only [Finset.mem_map]
      exact ⟨fun ⟨j', hj', hjj'⟩ ↦ hjj' ▸ Finset.mem_map.mp
          ((mem_oddPeakBlocks_interleaveWords_iff
            (T.map (Fin.castLEEmb hr)) _ hQno hPstep j').mp hj'),
        fun hj ↦ ⟨⟨j.1, by omega⟩, (mem_oddPeakBlocks_interleaveWords_iff
          (T.map (Fin.castLEEmb hr)) _ hQno hPstep _).mpr (Finset.mem_map.mpr hj), Fin.ext rfl⟩⟩
    have hteq : res.1 = t := Fin.ext (by
      dsimp [res, oddPeakExtract]; rw [hT₀_eq, Finset.card_map, hT])
    have hTeq : res.2.1.1 = T := by
      ext j
      have hjmem : j ∈ res.2.1.1 ↔ (Fin.castLE hr j : Fin ℓ) ∈
          (oddPeakBlocks P.1).map blockToIdx := by
        dsimp [res, oddPeakExtract]
        simp only [blockToIdx, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists, Fin.ext_iff, Fin.val_castLE]
        exact ⟨fun ⟨b, hb, hbj⟩ ↦ ⟨b, hb, hbj⟩, fun ⟨b, hb, hbj⟩ ↦ ⟨b, hb, hbj⟩⟩
      rw [hjmem, hT₀_eq, Finset.mem_map]
      exact ⟨fun ⟨a, ha, haj⟩ ↦ (Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) haj) : a = j) ▸ ha,
        fun hj ↦ ⟨j, hj, rfl⟩⟩
    refine oddPeakInSet_sigma_eq hteq hTeq fun i ↦ ?_
    dsimp only [res, oddPeakExtract]; rw [motzkinPathOfWord_step]
    let T₀_res := (oddPeakBlocks P.1).map blockToIdx
    let T₀ := T.map (Fin.castLEEmb hr)
    have heq_ext : ∀ (S₁ S₂ : Finset (Fin ℓ)) (_ : S₁ = S₂)
        {t₁ t₂ : Fin (min k r + 1)} (ht : t₁ = t₂)
        (hT1 : S₁ᶜ.card = ℓ - t₁.1) (hT2 : S₂ᶜ.card = ℓ - t₂.1)
        (wQ : Fin (2 * (ℓ - t₂.1)) → MotzkinStep)
        (wP : Fin (2 * ℓ) → MotzkinStep) (hw : wP = interleaveWords S₂ hT2 wQ)
        (j : Fin (2 * (ℓ - t₁.1))),
        extractWord S₁ hT1 wP j = wQ (Fin.cast (by rw [ht]) j) := by
      intro S₁ S₂ hS t₁ t₂ ht hT1 hT2 wQ wP hw j; subst hS; subst ht; subst hw
      exact congrFun (extractWord_interleaveWords _ hT2 wQ) j
    exact heq_ext _ _ hT₀_eq hteq _ _ Q.1.step P.1.1.step hPstep i

/-- Convolution enumeration of `lem:convol_binom_type`. -/
theorem card_NLP_oddPeakInSet (ℓ k r : ℕ) (hk : k ≤ ℓ) (hr : r ≤ ℓ) :
    Fintype.card { P : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks P, j.1 < r } =
      ∑ t : Fin (min k r + 1), r.choose t.1 * Fintype.card (GRP (ℓ - t.1) (ℓ - k)) := by
  rw [Fintype.card_congr (oddPeakInSetEquiv ℓ k r hk hr), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have htk : t.1 ≤ k := Nat.le_of_lt_succ (t.isLt.trans_le (Nat.succ_le_succ (min_le_left k r)))
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin,
    card_NLP_noOddPeak (ℓ - t.1) (k - t.1) (by omega), show (ℓ - t.1) - (k - t.1) = ℓ - k by omega]

private lemma uhdHeight_init {p : ℕ} (w : Fin (p + 1) → MotzkinStep) (t : Fin (p + 1)) :
    uhdHeight (Fin.init w) t = uhdHeight w t.castSucc := by
  rw [uhdHeight_def, uhdHeight_def, Fin.sum_univ_castSucc]
  have hlt : ¬ p < t.1 := by omega
  simp [Fin.init, hlt]

private lemma uhdHeight_snoc {p : ℕ} (w : Fin p → MotzkinStep) (s : MotzkinStep)
    (t : Fin (p + 2)) :
    uhdHeight (Fin.snoc w s) t =
      Fin.lastCases (uhdEndHeight w + uhdStepDelta s) (fun t' ↦ uhdHeight w t') t := by
  induction t using Fin.lastCases with
  | last => rw [Fin.lastCases_last, uhdHeight_last, uhdEndHeight_snoc]
  | cast t' =>
    rw [Fin.lastCases_castSucc, uhdHeight_def, uhdHeight_def, Fin.sum_univ_castSucc]
    have hlt : ¬ p < t'.1 := by omega
    simp [Fin.snoc_castSucc, hlt]

private lemma oddStepSplit_step_down_pos {ℓ k : ℕ} (hk : k ≤ ℓ) (P : NLP (2 * ℓ + 1) k)
    (hdown : P.1.step (Fin.last (2 * ℓ)) = .down) : 1 ≤ k := by
  by_contra hk0; have h0 : k = 0 := by omega
  have hd := (NLP.card_down_steps (n := 2 * ℓ + 1) (by omega) P).trans h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
  exact hd (Finset.mem_univ _) hdown

private lemma forall_oddPeakBlocks_lt_of_init {ℓ k k' r : ℕ} {P : NLP (2 * ℓ + 1) k}
    {Q : NLP (2 * ℓ) k'} (hinit : Q.1.step = Fin.init P.1.step) :
    (∀ j ∈ oddPeakBlocks P, j.1 < r) ↔ (∀ j ∈ oddPeakBlocks Q, j.1 < r) := by
  simp only [mem_oddPeakBlocks_iff, hinit, Fin.init]
  exact ⟨fun h j hj ↦ h ⟨j.1, by omega⟩ hj, fun h j hj ↦ h ⟨j.1, by omega⟩ hj⟩

private def oddStepDrop {ℓ k k' r : ℕ}
    (P : { P : NLP (2 * ℓ + 1) k // ∀ j ∈ oddPeakBlocks P, j.1 < r })
    (hend : (0 : ℤ) + uhdEndHeight (Fin.init P.1.1.step) = (2 * ℓ - 2 * k' : ℕ)) :
    { Q : NLP (2 * ℓ) k' // ∀ j ∈ oddPeakBlocks Q, j.1 < r } :=
  let w := Fin.init P.1.1.step
  have hnn : ∀ t : Fin (2 * ℓ + 1), 0 ≤ (0 : ℤ) + uhdHeight w t := fun t ↦ by
    rw [zero_add, uhdHeight_init]
    have hh := motzkinPath_intCast_height P.1.1 t.castSucc
    simp only [Nat.cast_zero, zero_add] at hh; omega
  have hdyck : (motzkinPathOfWord 0 (2 * ℓ - 2 * k') w hnn hend).IsDyck := by
    rw [MotzkinPath.isDyck_iff, motzkinPathOfWord_step]; intro i; exact P.1.2 i.castSucc
  ⟨⟨motzkinPathOfWord 0 (2 * ℓ - 2 * k') w hnn hend, hdyck⟩,
    (forall_oddPeakBlocks_lt_of_init (motzkinPathOfWord_step 0 (2 * ℓ - 2 * k') w hnn hend)).mp P.2⟩

private def oddStepAppend {ℓ k k' r : ℕ}
    (Q : { Q : NLP (2 * ℓ) k' // ∀ j ∈ oddPeakBlocks Q, j.1 < r })
    (s : MotzkinStep) (hs : s ≠ .level)
    (hend : (0 : ℤ) + uhdEndHeight (Fin.snoc Q.1.1.step s) = (2 * ℓ + 1 - 2 * k : ℕ)) :
    { P : NLP (2 * ℓ + 1) k // ∀ j ∈ oddPeakBlocks P, j.1 < r } :=
  let w := Fin.snoc Q.1.1.step s
  have hnn : ∀ t : Fin (2 * ℓ + 2), 0 ≤ (0 : ℤ) + uhdHeight w t := fun t ↦ by
    rw [zero_add, uhdHeight_snoc]
    induction t using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      rw [uhdEndHeight_snoc] at hend
      omega
    | cast t' =>
      rw [Fin.lastCases_castSucc]
      have hh := motzkinPath_intCast_height Q.1.1 t'
      simp only [Nat.cast_zero, zero_add] at hh; omega
  have hdyck : (motzkinPathOfWord 0 (2 * ℓ + 1 - 2 * k) w hnn hend).IsDyck := by
    rw [MotzkinPath.isDyck_iff, motzkinPathOfWord_step]
    exact Fin.lastCases (by simpa [w, Fin.snoc_last] using hs)
      (fun j ↦ by simpa [w, Fin.snoc_castSucc] using Q.1.2 j)
  ⟨⟨motzkinPathOfWord 0 (2 * ℓ + 1 - 2 * k) w hnn hend, hdyck⟩,
    (forall_oddPeakBlocks_lt_of_init (by
      rw [motzkinPathOfWord_step]; ext i; simp [w, Fin.init])).mpr Q.2⟩

private def oddStepSplitEquivZero (ℓ r : ℕ) :
    { P : NLP (2 * ℓ + 1) 0 // ∀ j ∈ oddPeakBlocks P, j.1 < r } ≃
      { Q : NLP (2 * ℓ) 0 // ∀ j ∈ oddPeakBlocks Q, j.1 < r } ⊕ Empty where
  toFun P :=
    have hup : P.1.1.step (Fin.last (2 * ℓ)) = .up := by
      cases h : P.1.1.step (Fin.last (2 * ℓ)) with
      | up => rfl
      | level => exact absurd h (P.1.2 (Fin.last (2 * ℓ)))
      | down => exact absurd (oddStepSplit_step_down_pos (Nat.zero_le ℓ) P.1 h) (by omega)
    Sum.inl (oddStepDrop P (by
      have hi := uhdEndHeight_init_add_last P.1.1.step
      have he := motzkinPath_intCast_end P.1.1
      rw [hup, uhdStepDelta_up] at hi; omega))
  invFun
  | Sum.inl Q => oddStepAppend Q .up (by decide) (by
      rw [uhdEndHeight_snoc, uhdStepDelta_up]
      have he := motzkinPath_intCast_end Q.1.1; omega)
  | Sum.inr y => y.elim
  left_inv P := by
    have hup : P.1.1.step (Fin.last (2 * ℓ)) = .up := by
      cases h : P.1.1.step (Fin.last (2 * ℓ)) with
      | up => rfl
      | level => exact absurd h (P.1.2 (Fin.last (2 * ℓ)))
      | down => exact absurd (oddStepSplit_step_down_pos (Nat.zero_le ℓ) P.1 h) (by omega)
    apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
    simp only [oddStepAppend, oddStepDrop, motzkinPathOfWord_step]
    ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.snoc_castSucc, Fin.init]) i
    simpa [Fin.snoc_last] using hup.symm
  right_inv x := by
    rcases x with Q | y
    · dsimp only; congr 1; apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
      simp only [oddStepDrop, oddStepAppend, motzkinPathOfWord_step]
      ext i; simp [Fin.init, Fin.snoc_castSucc]
    · exact y.elim

private def oddStepSplitEquivSucc (ℓ k' r : ℕ) (hk : k' + 1 ≤ ℓ) :
    { P : NLP (2 * ℓ + 1) (k' + 1) // ∀ j ∈ oddPeakBlocks P, j.1 < r } ≃
      { Q : NLP (2 * ℓ) (k' + 1) // ∀ j ∈ oddPeakBlocks Q, j.1 < r } ⊕
        { Q : NLP (2 * ℓ) k' // ∀ j ∈ oddPeakBlocks Q, j.1 < r } where
  toFun P :=
    if hup : P.1.1.step (Fin.last (2 * ℓ)) = .up then
      Sum.inl (oddStepDrop P (by
        have hi := uhdEndHeight_init_add_last P.1.1.step
        have he := motzkinPath_intCast_end P.1.1
        rw [hup, uhdStepDelta_up] at hi; omega))
    else
      have hdown : P.1.1.step (Fin.last (2 * ℓ)) = .down := by
        cases h : P.1.1.step (Fin.last (2 * ℓ)) with
        | up => exact absurd h hup
        | level => exact absurd h (P.1.2 (Fin.last (2 * ℓ)))
        | down => rfl
      Sum.inr (oddStepDrop P (by
        have hi := uhdEndHeight_init_add_last P.1.1.step
        have he := motzkinPath_intCast_end P.1.1
        rw [hdown, uhdStepDelta_down] at hi; omega))
  invFun
  | Sum.inl Q => oddStepAppend Q .up (by decide) (by
      rw [uhdEndHeight_snoc, uhdStepDelta_up]
      have he := motzkinPath_intCast_end Q.1.1; omega)
  | Sum.inr Q => oddStepAppend Q .down (by decide) (by
      rw [uhdEndHeight_snoc, uhdStepDelta_down]
      have he := motzkinPath_intCast_end Q.1.1; omega)
  left_inv P := by
    dsimp only; split_ifs with hup
    · apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
      simp only [oddStepAppend, oddStepDrop, motzkinPathOfWord_step]
      ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.snoc_castSucc, Fin.init]) i
      simpa [Fin.snoc_last] using hup.symm
    · have hdown : P.1.1.step (Fin.last (2 * ℓ)) = .down := by
        cases h : P.1.1.step (Fin.last (2 * ℓ)) with
        | up => exact absurd h hup
        | level => exact absurd h (P.1.2 (Fin.last (2 * ℓ)))
        | down => rfl
      apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
      simp only [oddStepAppend, oddStepDrop, motzkinPathOfWord_step]
      ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.snoc_castSucc, Fin.init]) i
      simpa [Fin.snoc_last] using hdown.symm
  right_inv x := by
    rcases x with Q | Q
    · dsimp only
      have hs : ∀ (hs' : (.up : MotzkinStep) ≠ .level)
          (hend : (0 : ℤ) + uhdEndHeight (Fin.snoc Q.1.1.step .up) =
            (2 * ℓ + 1 - 2 * (k' + 1) : ℕ)),
          (oddStepAppend Q .up hs' hend).1.1.step (Fin.last (2 * ℓ)) = .up := fun _ _ ↦ by
        simp only [oddStepAppend, motzkinPathOfWord_step, Fin.snoc_last]
      split_ifs with h'
      · congr 1; apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
        simp only [oddStepDrop, oddStepAppend, motzkinPathOfWord_step]
        ext i; simp [Fin.init, Fin.snoc_castSucc]
      · exact absurd (hs _ _) h'
    · dsimp only
      have hns : ∀ (hs' : (.down : MotzkinStep) ≠ .level)
          (hend : (0 : ℤ) + uhdEndHeight (Fin.snoc Q.1.1.step .down) =
            (2 * ℓ + 1 - 2 * (k' + 1) : ℕ)),
          (oddStepAppend Q .down hs' hend).1.1.step (Fin.last (2 * ℓ)) ≠ .up := fun _ _ ↦ by
        simp only [oddStepAppend, motzkinPathOfWord_step, Fin.snoc_last]; decide
      split_ifs with h'
      · exact absurd h' (hns _ _)
      · congr 1; apply Subtype.ext; apply Subtype.ext; apply MotzkinPath.step_injective
        simp only [oddStepDrop, oddStepAppend, motzkinPathOfWord_step]
        ext i; simp [Fin.init, Fin.snoc_castSucc]

/-- **Odd-length last-step splitting** (combinatorial core of `lem:convol_binom_type_odd`):
removing the last step `.up` or `.down` from `NLP (2 * ℓ + 1) k` preserves `oddPeakBlocks`. -/
def oddStepSplitEquiv (ℓ k r : ℕ) (hk : k ≤ ℓ) :
    { P : NLP (2 * ℓ + 1) k // ∀ j ∈ oddPeakBlocks P, j.1 < r } ≃
      { Q : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks Q, j.1 < r } ⊕
        (match k with
        | 0 => Empty
        | k' + 1 => { Q : NLP (2 * ℓ) k' // ∀ j ∈ oddPeakBlocks Q, j.1 < r }) :=
  match k with
  | 0 => oddStepSplitEquivZero ℓ r
  | k' + 1 => oddStepSplitEquivSucc ℓ k' r hk

theorem card_NLP_odd_oddPeakInSet (ℓ k r : ℕ) (hk : k ≤ ℓ) :
    Fintype.card { P : NLP (2 * ℓ + 1) k // ∀ j ∈ oddPeakBlocks P, j.1 < r } =
      Fintype.card { Q : NLP (2 * ℓ) k // ∀ j ∈ oddPeakBlocks Q, j.1 < r } +
        if 1 ≤ k then
          Fintype.card { Q : NLP (2 * ℓ) (k - 1) // ∀ j ∈ oddPeakBlocks Q, j.1 < r }
        else 0 := by
  cases k with
  | zero =>
    rw [Fintype.card_congr (oddStepSplitEquiv ℓ 0 r hk), Fintype.card_sum, Fintype.card_empty]
    simp
  | succ k' =>
    rw [Fintype.card_congr (oddStepSplitEquiv ℓ (k' + 1) r hk), Fintype.card_sum]
    simp

/-! ## 5. Standard Young Tableaux ↔ Generalized Dyck Paths (`rem:syt-nlp-bijection`) -/

private lemma list_take_count_eq_sum :
    ∀ (r : List ℕ) (m a : ℕ),
      (r.take m).count a = ∑ j : Fin r.length, if j.1 < m ∧ r[j.1] = a then 1 else 0
  | [], _, _ => by simp
  | x :: xs, 0, a => by simp
  | x :: xs, m + 1, a => by
    rw [List.take_succ_cons, List.count_cons, list_take_count_eq_sum xs m a]; symm
    rw [← Equiv.sum_comp (finCongr List.length_cons.symm), Fin.sum_univ_succ]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Nat.zero_lt_succ, true_and,
      List.getElem_cons_zero, Fin.val_succ, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
    by_cases hxa : x = a <;> simp [hxa]; ring

private lemma list_length_eq_count_zero_add_one :
    ∀ (r : List ℕ), (∀ a ∈ r, a < 2) → r.length = r.count 0 + r.count 1
  | [], _ => by simp
  | x :: xs, hx => by
    have hx0 : x < 2 := hx x (by simp)
    have ih := list_length_eq_count_zero_add_one xs fun a ha ↦ hx a (by simp [ha])
    simp only [List.length_cons, List.count_cons]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp <;> omega

private lemma list_count_eq_zero_of_lt_two {r : List ℕ} (hr : ∀ a ∈ r, a < 2) {k : ℕ}
    (hk : 2 ≤ k) : r.count k = 0 := by
  rw [List.count_eq_zero]; intro hmem; have := hr k hmem; omega

private lemma uhdHeight_of_list {r : List ℕ} (hr : ∀ a ∈ r, a < 2) {n : ℕ} (hn : r.length = n)
    {w : Fin n → MotzkinStep} (hw : ∀ t : Fin n, w t = if r[t.1]'(hn ▸ t.2) = 0 then .up else .down)
    {m : ℕ} (hm : m ≤ n) :
    uhdHeight w ⟨m, by omega⟩ = ((r.take m).count 0 : ℤ) - ((r.take m).count 1 : ℤ) := by
  rw [uhdHeight_def, list_take_count_eq_sum, list_take_count_eq_sum]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp (finCongr hn)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hlt : r[t.1] < 2 := hr r[t.1] (List.getElem_mem _)
  have hwt := hw (Fin.cast hn t)
  simp only [finCongr_apply, hwt, Fin.val_cast]
  by_cases htm : t.1 < m
  · rcases (by omega : r[t.1] = 0 ∨ r[t.1] = 1) with h | h <;> simp [htm, h]
  · simp [htm]

private lemma isLatticeWord_twoRow_iff {n : ℕ} {r : List ℕ} (hrlen : r.length = n)
    (hr2 : ∀ a ∈ r, a < 2) :
    r.IsLatticeWord ↔ ∀ (m : ℕ), m ≤ n → (r.take m).count 1 ≤ (r.take m).count 0 := by
  rw [List.isLatticeWord_iff]
  refine ⟨fun h m _ ↦ h (r.take m) (List.take_prefix m r) 0, fun h p hp i ↦ ?_⟩
  obtain ⟨q, hq⟩ := hp
  have hpeq : p = r.take p.length := by rw [← hq, List.take_left]
  have hplen : p.length ≤ n := by rw [← hrlen, ← hq, List.length_append]; omega
  cases i with
  | zero => rw [hpeq]; exact h p.length hplen
  | succ i' =>
    have hp2 : ∀ a ∈ p, a < 2 := fun a ha ↦ hr2 a (hq ▸ List.mem_append_left q ha)
    rw [list_count_eq_zero_of_lt_two hp2 (by omega)]; exact Nat.zero_le _

private lemma twoRow_list_bounds {n k : ℕ} (hk : 2 * k ≤ n) {r : List ℕ}
    (hrc : ∀ i, r.count i = (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).rowLen i) :
    (∀ a ∈ r, a < 2) ∧ r.length = n := by
  have hr2 : ∀ a ∈ r, a < 2 := fun a ha ↦ by
    by_contra hge
    have hpos : 0 < r.count a := List.count_pos_iff.mpr ha
    have h0 := hrc (a - 2 + 2)
    rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two, show a - 2 + 2 = a by omega] at h0
    omega
  have hrlen : r.length = n := by
    rw [list_length_eq_count_zero_add_one r hr2, hrc 0, hrc 1,
      YoungDiagram.rowLen_ofPartition_twoRow_zero, YoungDiagram.rowLen_ofPartition_twoRow_one]
    omega
  exact ⟨hr2, hrlen⟩

private def latticeWordToNLPEquiv (n k : ℕ) (hk : 2 * k ≤ n) :
    { r : List ℕ // r.IsLatticeWord ∧
      ∀ i, r.count i = (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).rowLen i } ≃
      NLP n k where
  toFun r :=
    have ⟨hr2, hrlen⟩ := twoRow_list_bounds hk r.2.2
    let w : Fin n → MotzkinStep := fun t ↦ if r.1[t.1]'(by omega) = 0 then .up else .down
    have hht : ∀ (m : ℕ) (hm : m ≤ n),
        uhdHeight w ⟨m, by omega⟩ = ((r.1.take m).count 0 : ℤ) - ((r.1.take m).count 1 : ℤ) :=
      fun m hm ↦ uhdHeight_of_list hr2 hrlen (fun _ ↦ rfl) hm
    have hnn : ∀ t : Fin (n + 1), 0 ≤ (0 : ℤ) + uhdHeight w t := fun t ↦ by
      rw [zero_add, show t = ⟨t.1, by omega⟩ from Fin.ext rfl, hht t.1 (Nat.lt_succ_iff.mp t.2)]
      have hle := (isLatticeWord_twoRow_iff hrlen hr2).mp r.2.1 t.1 (Nat.lt_succ_iff.mp t.2)
      omega
    have hend : (0 : ℤ) + uhdEndHeight w = (n - 2 * k : ℕ) := by
      rw [zero_add, ← uhdHeight_last, show Fin.last n = ⟨n, Nat.lt_succ_self n⟩ from rfl,
        hht n le_rfl, List.take_of_length_le hrlen.le, r.2.2 0, r.2.2 1,
        YoungDiagram.rowLen_ofPartition_twoRow_zero, YoungDiagram.rowLen_ofPartition_twoRow_one]
      omega
    have hdyck : (motzkinPathOfWord 0 (n - 2 * k) w hnn hend).IsDyck := by
      rw [MotzkinPath.isDyck_iff, motzkinPathOfWord_step]
      intro i; dsimp only [w]; split_ifs <;> decide
    ⟨motzkinPathOfWord 0 (n - 2 * k) w hnn hend, hdyck⟩
  invFun P :=
    let r : List ℕ := List.ofFn (fun t : Fin n ↦ if P.1.step t = .up then 0 else 1)
    have hrlen : r.length = n := List.length_ofFn
    have hr2 : ∀ a ∈ r, a < 2 := fun a ha ↦ by
      simp only [r, List.mem_ofFn] at ha; rcases ha with ⟨t, rfl⟩; split_ifs <;> omega
    have hw : ∀ t : Fin n, P.1.step t = if r[t.1]'(by omega) = 0 then .up else .down :=
      fun t ↦ by
        simp only [r, List.getElem_ofFn]
        cases hst : P.1.step t <;> [simp; exact absurd hst (P.2 t); simp]
    have hht : ∀ (m : ℕ) (hm : m ≤ n),
        uhdHeight P.1.step ⟨m, by omega⟩ =
          ((r.take m).count 0 : ℤ) - ((r.take m).count 1 : ℤ) :=
      fun m hm ↦ uhdHeight_of_list hr2 hrlen hw hm
    have hrL : r.IsLatticeWord := (isLatticeWord_twoRow_iff hrlen hr2).mpr fun m hm ↦ by
      have hh := motzkinPath_intCast_height P.1 ⟨m, by omega⟩
      have heq := hht m hm
      simp only [Nat.cast_zero, zero_add] at hh; omega
    have hrc : ∀ i, r.count i =
        (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).rowLen i := fun i ↦ by
      match i with
      | 0 =>
        rw [YoungDiagram.rowLen_ofPartition_twoRow_zero, ← NLP.card_up_steps hk P,
          Finset.card_filter]
        have hc := list_take_count_eq_sum r r.length 0
        rw [List.take_length] at hc; rw [hc, ← Equiv.sum_comp (finCongr hrlen.symm)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [r, finCongr_apply, Fin.val_cast, List.getElem_ofFn, hrlen, t.isLt, true_and]
        cases hst : P.1.step t <;> [simp; exact absurd hst (P.2 t); simp]
      | 1 =>
        rw [YoungDiagram.rowLen_ofPartition_twoRow_one, ← NLP.card_down_steps hk P,
          Finset.card_filter]
        have hc := list_take_count_eq_sum r r.length 1
        rw [List.take_length] at hc; rw [hc, ← Equiv.sum_comp (finCongr hrlen.symm)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [r, finCongr_apply, Fin.val_cast, List.getElem_ofFn, hrlen, t.isLt, true_and]
        cases hst : P.1.step t <;> [simp; exact absurd hst (P.2 t); simp]
      | i' + 2 =>
        rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two]
        exact list_count_eq_zero_of_lt_two hr2 (by omega)
    ⟨r, hrL, hrc⟩
  left_inv r := by
    apply Subtype.ext; dsimp only
    have ⟨hr2, hrlen⟩ := twoRow_list_bounds hk r.2.2
    refine List.ext_getElem (by simp [hrlen]) fun i hi _ ↦ ?_
    simp only [List.getElem_ofFn, motzkinPathOfWord_step]
    have hi' : i < r.1.length := by simpa [List.length_ofFn, hrlen] using hi
    have hlt : r.1[i]'hi' < 2 := hr2 _ (List.getElem_mem hi')
    rcases (by omega : r.1[i]'hi' = 0 ∨ r.1[i]'hi' = 1) with h | h <;> simp [h]
  right_inv P := by
    apply Subtype.ext; apply MotzkinPath.step_injective; ext t
    simp only [motzkinPathOfWord_step, List.getElem_ofFn]
    cases hst : P.1.step t <;> [simp; exact absurd hst (P.2 t); simp]

/-- Row-count difference `a_m - b_m` among labels `< m` in a two-row SYT `T`
(`row 0` count minus `row 1` count). -/
def sytRowDiff {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (m : ℕ) : ℤ :=
  ((Finset.univ.filter fun x :
      Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card ↦
        (x : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x = 0).card : ℤ) -
    ((Finset.univ.filter fun x :
      Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card ↦
        (x : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x = 1).card : ℤ)

theorem sytRowDiff_def {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (m : ℕ) :
    sytRowDiff hk T m =
      ((Finset.univ.filter fun x :
        Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card ↦
          (x : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x = 0).card : ℤ) -
      ((Finset.univ.filter fun x :
        Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card ↦
          (x : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x = 1).card : ℤ) := by
  rw [sytRowDiff]

/-- **SYT to Generalized Dyck path bijection** (`rem:syt-nlp-bijection`): maps a standard
Young tableau of two-row shape `(n - k, k)` to `NLP n k` (`i`-th step is `U` iff `i` is in row
`0`, and `D` iff `i` is in row `1`). -/
noncomputable def sytToNLPEquiv (n k : ℕ) (hk : 2 * k ≤ n) :
    StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)) ≃
      NLP n k :=
  (StandardYoungTableau.latticeWordEquiv _).trans (latticeWordToNLPEquiv n k hk)

private lemma sytToNLPEquiv_step {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (t : Fin n) :
    (sytToNLPEquiv n k hk T).1.step t =
      if YoungTableau.rowIndex T.toTableau
          ⟨t.1, by rw [YoungDiagram.card_ofPartition]; exact t.2⟩ = 0
        then .up else .down := by
  simp only [sytToNLPEquiv, Equiv.trans_apply, latticeWordToNLPEquiv, Equiv.coe_fn_mk,
    motzkinPathOfWord_step]
  have hval := StandardYoungTableau.latticeWordEquiv_apply_val T
  have hget := StandardYoungTableau.getElem_rowWord T t.1
    (by rw [StandardYoungTableau.length_rowWord, YoungDiagram.card_ofPartition]; exact t.2)
  have heq : (StandardYoungTableau.latticeWordEquiv _ T).1[t.1]'(by
      rw [hval, StandardYoungTableau.length_rowWord, YoungDiagram.card_ofPartition]; exact t.2) =
      YoungTableau.rowIndex T.toTableau ⟨t.1, by
        rw [YoungDiagram.card_ofPartition]; exact t.2⟩ := by
    simp only [hval, hget]
  simp only [heq]

private lemma twoRow_rowIndex_lt_two {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (x : Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card) :
    YoungTableau.rowIndex T.toTableau x < 2 :=
  lt_of_lt_of_le (YoungTableau.rowIndex_lt_colLen_zero T.toTableau x)
    (YoungDiagram.colLen_zero_ofPartition_twoRow_le n k hk)

theorem sytRowDiff_eq_height {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (m : ℕ) (hm : m ≤ n) :
    sytRowDiff hk T m = ((sytToNLPEquiv n k hk T).1.height ⟨m, by omega⟩ : ℤ) := by
  have hh := motzkinPath_intCast_height (sytToNLPEquiv n k hk T).1 ⟨m, by omega⟩
  rw [Nat.cast_zero, zero_add] at hh
  rw [hh, uhdHeight_def, sytRowDiff_def]
  have hcard : (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card = n :=
    YoungDiagram.card_ofPartition _
  rw [← Finset.sum_boole, ← Finset.sum_boole]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp (finCongr hcard)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hlt := twoRow_rowIndex_lt_two hk T t
  have hst := sytToNLPEquiv_step hk T (Fin.cast hcard t)
  simp only [finCongr_apply, Fin.val_cast] at hst ⊢
  rw [hst]
  by_cases htm : t.1 < m
  · rcases (by omega : YoungTableau.rowIndex T.toTableau t = 0 ∨
      YoungTableau.rowIndex T.toTableau t = 1) with h | h <;> simp [htm, h]
  · simp [htm]

theorem mem_sytDes_iff_isPeakAt {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (j : ℕ) :
    j ∈ DualEquivalence.sytDes T ↔
      ∃ hj : j + 1 < n, IsPeakAt (sytToNLPEquiv n k hk T) ⟨j + 1, by omega⟩ := by
  have hcard : (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card = n :=
    YoungDiagram.card_ofPartition _
  rw [DualEquivalence.mem_sytDes_iff]
  constructor
  · rintro ⟨hj, hlt⟩
    have hj' : j + 1 < n := hcard ▸ hj
    refine ⟨hj', (isPeakAt_def _ _).mpr ⟨⟨j, by omega⟩, hj', rfl, ?_, ?_⟩⟩
    · rw [sytToNLPEquiv_step hk T ⟨j, by omega⟩]
      have h1 := twoRow_rowIndex_lt_two hk T ⟨j, by omega⟩
      have h2 := twoRow_rowIndex_lt_two hk T ⟨j + 1, hj⟩
      simp only [show YoungTableau.rowIndex T.toTableau ⟨j, by omega⟩ = 0 by omega, ↓reduceIte]
    · rw [sytToNLPEquiv_step hk T ⟨j + 1, hj'⟩]
      have h1 := twoRow_rowIndex_lt_two hk T ⟨j, by omega⟩
      have h2 := twoRow_rowIndex_lt_two hk T ⟨j + 1, hj⟩
      simp only [show YoungTableau.rowIndex T.toTableau ⟨j + 1, hj⟩ ≠ 0 by omega, ↓reduceIte]
  · rintro ⟨hj, hp_peak⟩
    rcases (isPeakAt_def _ _).mp hp_peak with ⟨i, hi, hp, hu, hd⟩
    dsimp only at hp
    have hieq : i.1 = j := by omega
    let N := (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)).card
    have hj' : j + 1 < N := by omega
    refine ⟨hj', ?_⟩
    rw [sytToNLPEquiv_step hk T i] at hu
    rw [sytToNLPEquiv_step hk T ⟨i.1 + 1, hi⟩] at hd
    have hi0 : YoungTableau.rowIndex T.toTableau ⟨j, by omega⟩ = 0 := by
      have h1 : (⟨i.1, by omega⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext hieq
      rw [← h1]; split_ifs at hu with h; exact h
    have hi1 : YoungTableau.rowIndex T.toTableau ⟨j + 1, hj'⟩ ≠ 0 := by
      have h2 : (⟨(⟨i.1 + 1, hi⟩ : Fin n).1, by omega⟩ : Fin N) =
          ⟨j + 1, hj'⟩ := Fin.ext (by dsimp only; omega)
      rw [← h2]; split_ifs at hd with h; exact h
    have hlt := twoRow_rowIndex_lt_two hk T ⟨j + 1, hj'⟩
    omega

theorem mem_sytDes_odd_iff_mem_oddPeakBlocks {n k : ℕ} (hk : 2 * k ≤ n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)))
    (j : ℕ) :
    (j ∈ DualEquivalence.sytDes T ∧ Odd (sytRowDiff hk T (j + 1))) ↔
      ∃ d : Fin (n / 2), j = 2 * d.1 ∧ d ∈ oddPeakBlocks (sytToNLPEquiv n k hk T) := by
  constructor
  · rintro ⟨hdes, hodd⟩
    obtain ⟨hj, hpeak⟩ := (mem_sytDes_iff_isPeakAt hk T j).mp hdes
    rw [sytRowDiff_eq_height hk T (j + 1) (by omega), Int.odd_natCast] at hodd
    obtain ⟨d, hd, hjd⟩ :=
      (isPeakAt_and_odd_iff_exists_mem_oddPeakBlocks (sytToNLPEquiv n k hk T)
        ⟨j + 1, by omega⟩).mp ⟨hpeak, hodd⟩
    dsimp only at hjd; exact ⟨d, by omega, hd⟩
  · rintro ⟨d, rfl, hd⟩
    have hj : 2 * d.1 + 1 < n := by have := d.isLt; omega
    have hmem := (mem_oddPeakBlocks_iff_isPeakAt_odd (sytToNLPEquiv n k hk T) d).mp hd
    refine ⟨(mem_sytDes_iff_isPeakAt hk T (2 * d.1)).mpr ⟨hj, hmem.1⟩, ?_⟩
    rw [sytRowDiff_eq_height hk T (2 * d.1 + 1) (by omega), Int.odd_natCast]
    exact hmem.2

theorem card_twoRow_syt_eq_card_NLP (n k : ℕ) (hk : 2 * k ≤ n) :
    standardCount (YoungDiagram.ofPartition (Nat.Partition.twoRow n k hk)) =
      Fintype.card (NLP n k) := by
  rw [TauCeti.standardCount_def, Fintype.card_congr (sytToNLPEquiv n k hk)]

end Papers.arxiv_2307_15985
