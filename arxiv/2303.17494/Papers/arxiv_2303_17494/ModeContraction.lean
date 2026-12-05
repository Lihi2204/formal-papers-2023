module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.CumulativeRDM

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Fin

/-!
# Mode-Contraction Superoperator and RDM Inversion (§4.1 & §4.4.1)

Formalizes the mode-contraction superoperator `T[ρ]` (`Eq. 592`) and the exact exponential and
alternating inversion relations (`Eqs. 596, 600`) between `reducedDensityMat` and `cumulativeRDM`
of Etienne Granet, *"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_17494.modeContractOp`, `Papers.arxiv_2303_17494.cumulativeRDMSlice`:
  mode-contraction superoperator `T[ρ]` (`Eq. 592`) and ambient `k`-in-`S` slice of
  `cumulativeRDMState`.
* `Papers.arxiv_2303_17494.tsum_modeContractOp_reducedDensityMatState`,
  `Papers.arxiv_2303_17494.tsum_modeContractOp_reducedDensityMat`: exponential relation
  `ρ_S^{cumul} = ∑' k, (k!)⁻¹ T^k[ρ_S]` (`Eq. 596`).
* `Papers.arxiv_2303_17494.tsum_alt_modeContractOp_cumulativeRDMState`,
  `Papers.arxiv_2303_17494.tsum_alt_modeContractOp_cumulativeRDM`: alternating inversion
  `ρ_S = ∑' k, (-1)^k (k!)⁻¹ T^k[ρ_S^{cumul}]` (`Eq. 600`).

## Source correspondence

In `main.tex` (`arXiv:2303.17494v1`):
* §4.1 (L589–602, Eqs. 592, 596, 600): `modeContractOp`,
  `tsum_modeContractOp_reducedDensityMat`, `tsum_alt_modeContractOp_cumulativeRDM`.
* §4.4.1 (L688–697): multi-box parameterization `S : Finset (Fin n)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Combinatorial Slice-Splitting Bijection -/

private abbrev SliceInS {n : ℕ} (S : Finset (Fin n)) : Type :=
  {w : WaveletMode n // w.box ∈ S}

private abbrev SliceDom (n K : ℕ) (S : Finset (Fin n)) (k : ℕ) : Type :=
  {R : Fin K → WaveletMode n //
    StrictMono R ∧ (Finset.univ.filter fun j ↦ (R j).box ∈ S).card = k}

private lemma strictMono_succAbove_comp {n K : ℕ} {R : Fin (K + 1) → WaveletMode n}
    (hR : StrictMono R) (j₀ : Fin (K + 1)) :
    StrictMono (fun l : Fin K ↦ R (j₀.succAbove l)) :=
  hR.comp j₀.strictMono_succAbove

private lemma sliceSplit_toFun_card {n K k : ℕ} (S : Finset (Fin n))
    (R : SliceDom n (K + 1) S (k + 1)) (i : Fin (k + 1)) :
    let s := Finset.univ.filter fun j : Fin (K + 1) ↦ (R.1 j).box ∈ S
    let j₀ : Fin (K + 1) := s.orderEmbOfFin R.2.2 i
    (Finset.univ.filter fun l : Fin K ↦ (R.1 (j₀.succAbove l)).box ∈ S).card = k := by
  intro s j₀
  have hj₀_mem : j₀ ∈ s := Finset.orderEmbOfFin_mem s R.2.2 i
  have himg : (Finset.univ.filter fun l : Fin K ↦ (R.1 (j₀.succAbove l)).box ∈ S).image
      j₀.succAbove = s.erase j₀ := by
    ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, s]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨Fin.succAbove_ne j₀ l, hl⟩
    · rintro ⟨hne, hjS⟩
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨l, hl ▸ hjS, hl⟩
  have hc : ((Finset.univ.filter fun l : Fin K ↦ (R.1 (j₀.succAbove l)).box ∈ S).image
      j₀.succAbove).card =
      (Finset.univ.filter fun l : Fin K ↦ (R.1 (j₀.succAbove l)).box ∈ S).card :=
    Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := j₀))
  rw [himg, Finset.card_erase_of_mem hj₀_mem, R.2.2] at hc
  omega

private def sliceSplitToFun {n K k : ℕ} (S : Finset (Fin n))
    (q : SliceDom n (K + 1) S (k + 1) × Fin (k + 1)) :
    {p : SliceInS S × SliceDom n K S k // p.1.1 ∉ Set.range p.2.1} :=
  let R := q.1
  let s := Finset.univ.filter fun j : Fin (K + 1) ↦ (R.1 j).box ∈ S
  let j₀ : Fin (K + 1) := s.orderEmbOfFin R.2.2 q.2
  have hj₀_box : (R.1 j₀).box ∈ S := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem s R.2.2 q.2)).2
  let R' : Fin K → WaveletMode n := fun l ↦ R.1 (j₀.succAbove l)
  have hnot : R.1 j₀ ∉ Set.range R' := by
    rintro ⟨l, hl⟩; exact Fin.succAbove_ne j₀ l (R.2.1.injective hl)
  ⟨(⟨R.1 j₀, hj₀_box⟩, ⟨R', strictMono_succAbove_comp R.2.1 j₀,
    sliceSplit_toFun_card S R q.2⟩), hnot⟩

private lemma cons_injective_of_notMem {n K : ℕ} {w : WaveletMode n}
    {R' : Fin K → WaveletMode n} (hR' : Function.Injective R') (hnot : w ∉ Set.range R') :
    Function.Injective (Fin.cons w R') := by
  intro a b hab
  revert hab
  refine Fin.cases (fun hb ↦ ?_) (fun a' ha ↦ ?_) a
  · revert hb
    refine Fin.cases (fun _ ↦ rfl) (fun b' hb' ↦ ?_) b
    simp only [Fin.cons_zero, Fin.cons_succ] at hb'
    exact absurd ⟨b', hb'.symm⟩ hnot
  · revert ha
    refine Fin.cases (fun ha' ↦ ?_) (fun b' hab' ↦ ?_) b
    · simp only [Fin.cons_succ, Fin.cons_zero] at ha'
      exact absurd ⟨a', ha'⟩ hnot
    · simp only [Fin.cons_succ] at hab'
      exact congrArg Fin.succ (hR' hab')

private lemma sliceSplit_inv_card {n K k : ℕ} (S : Finset (Fin n)) (w : SliceInS S)
    (R' : SliceDom n K S k) (hInj : Function.Injective (Fin.cons w.1 R'.1)) :
    let sp := (Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm
      ⟨Fin.cons w.1 R'.1, hInj⟩
    (Finset.univ.filter fun j : Fin (K + 1) ↦ (sp.1.1 j).box ∈ S).card = k + 1 := by
  intro sp
  let tup : Fin (K + 1) → WaveletMode n := Fin.cons w.1 R'.1
  have hp_eq : tup = sp.1.1 ∘ sp.2 := strictMonoProdPerm_apply_symm hInj
  have hbij1 : (Finset.univ.filter fun j : Fin (K + 1) ↦ (sp.1.1 j).box ∈ S).card =
      (Finset.univ.filter fun j : Fin (K + 1) ↦ (tup j).box ∈ S).card := by
    refine Finset.card_bij (fun j _ ↦ sp.2.symm j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; simpa [hp_eq] using this⟩)
      (fun _ _ _ _ h ↦ sp.2.symm.injective h)
      (fun j hj ↦ ⟨sp.2 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; simpa [hp_eq] using this⟩, by simp⟩)
  have hsplit : (Finset.univ.filter fun j : Fin (K + 1) ↦ (tup j).box ∈ S) =
      insert 0 ((Finset.univ.filter fun l : Fin K ↦ (R'.1 l).box ∈ S).image Fin.succ) := by
    ext j; refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp [tup, w.2]
  rw [hbij1, hsplit, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Fin.succ_injective _), R'.2.2]

private def moveToFrontPerm {K : ℕ} (j₀ : Fin (K + 1)) : Equiv.Perm (Fin (K + 1)) where
  toFun i :=
    if i = 0 then j₀
    else if i.val ≤ j₀.val then ⟨i.val - 1, have := i.isLt; by omega⟩
    else i
  invFun j :=
    if j = j₀ then 0
    else if h : j.val < j₀.val then ⟨j.val + 1, have := j₀.isLt; by omega⟩
    else j
  left_inv i := Fin.ext <| by
    dsimp only
    have hj₀ : j₀.val < K + 1 := j₀.isLt
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hle : i.val ≤ j₀.val
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
        have hlt : (⟨i.val - 1, by omega⟩ : Fin (K + 1)) ≠ j₀ := fun heq ↦ by
          have := congrArg Fin.val heq; simp only at this; omega
        have hlt2 : (⟨i.val - 1, by omega⟩ : Fin (K + 1)).val < j₀.val := by simp; omega
        simp only [h0, ↓reduceIte, hle, hlt, hlt2, ↓reduceDIte]
        omega
      · have hne : i ≠ j₀ := fun heq ↦ hle (by rw [heq])
        have hnlt : ¬ i.val < j₀.val := by omega
        simp [h0, hle, hne, hnlt]
  right_inv j := Fin.ext <| by
    dsimp only
    have hj₀ : j₀.val < K + 1 := j₀.isLt
    by_cases heq : j = j₀
    · subst heq; simp
    · by_cases hlt : j.val < j₀.val
      · have hne0 : (⟨j.val + 1, by omega⟩ : Fin (K + 1)) ≠ 0 := fun h0 ↦ by
          have := congrArg Fin.val h0; simp at this
        have hle : (⟨j.val + 1, by omega⟩ : Fin (K + 1)).val ≤ j₀.val := by simp; omega
        simp only [heq, ↓reduceIte, hlt, ↓reduceDIte, hne0, hle]
        simp
      · have hne0 : j ≠ 0 := fun h0 ↦ hlt (by
          rw [h0]; exact Nat.pos_of_ne_zero fun hz ↦ heq (Fin.ext (by rw [h0]; simp [hz])))
        have hnle : ¬ j.val ≤ j₀.val := fun hle ↦
          hlt (lt_of_le_of_ne hle fun h ↦ heq (Fin.ext h))
        simp [heq, hlt, hne0, hnle]

private lemma moveToFrontPerm_zero {K : ℕ} (j₀ : Fin (K + 1)) :
    moveToFrontPerm j₀ 0 = j₀ := by
  simp [moveToFrontPerm]

private lemma moveToFrontPerm_succ {K : ℕ} (j₀ : Fin (K + 1)) (l : Fin K) :
    moveToFrontPerm j₀ l.succ = j₀.succAbove l := by
  apply Fin.ext
  dsimp only [moveToFrontPerm, Equiv.coe_fn_mk]
  rw [ite_eq_right (fun h ↦ absurd h (Fin.succ_ne_zero l))]
  by_cases hl : l.castSucc < j₀
  · have hle : l.succ.val ≤ j₀.val := hl
    rw [ite_eq_left hle, Fin.succAbove_of_castSucc_lt _ _ hl]; simp
  · have hnle : ¬ l.succ.val ≤ j₀.val := fun hle ↦ hl (by exact hle)
    rw [ite_eq_right hnle, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hl)]

private def sliceSplitInvFun {n K k : ℕ} (S : Finset (Fin n))
    (p : {p : SliceInS S × SliceDom n K S k // p.1.1 ∉ Set.range p.2.1}) :
    SliceDom n (K + 1) S (k + 1) × Fin (k + 1) :=
  let w := p.1.1
  let R' := p.1.2
  let tup : Fin (K + 1) → WaveletMode n := Fin.cons w.1 R'.1
  have hInj : Function.Injective tup := cons_injective_of_notMem R'.2.1.injective p.2
  let sp := (Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm ⟨tup, hInj⟩
  have hp_eq : tup = sp.1.1 ∘ sp.2 := strictMonoProdPerm_apply_symm hInj
  have hcardR := sliceSplit_inv_card S w R' hInj
  let R : SliceDom n (K + 1) S (k + 1) := ⟨sp.1.1, sp.1.2, hcardR⟩
  let s := Finset.univ.filter fun j : Fin (K + 1) ↦ (R.1 j).box ∈ S
  let j₀ : Fin (K + 1) := sp.2 0
  have hj₀_val : R.1 j₀ = w.1 := by
    have h := congrFun hp_eq 0
    simpa [tup, j₀, R] using h.symm
  have hj₀_mem : j₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_val ▸ w.2⟩
  ⟨R, (s.orderIsoOfFin hcardR).symm ⟨j₀, hj₀_mem⟩⟩

private lemma sliceSplit_left_inv {n K k : ℕ} (S : Finset (Fin n))
    (q : SliceDom n (K + 1) S (k + 1) × Fin (k + 1)) :
    sliceSplitInvFun S (sliceSplitToFun S q) = q := by
  rcases q with ⟨R, i⟩
  dsimp only [sliceSplitInvFun, sliceSplitToFun]
  set s := Finset.univ.filter fun j : Fin (K + 1) ↦ (R.1 j).box ∈ S
  set j₀ : Fin (K + 1) := s.orderEmbOfFin R.2.2 i
  let R' : Fin K → WaveletMode n := fun l ↦ R.1 (j₀.succAbove l)
  let tup : Fin (K + 1) → WaveletMode n := Fin.cons (R.1 j₀) R'
  let perm : Equiv.Perm (Fin (K + 1)) := moveToFrontPerm j₀
  have hperm_eq : tup = R.1 ∘ perm := by
    funext a
    cases a using Fin.cases with
    | zero => simp [tup, perm, moveToFrontPerm_zero]
    | succ l => simp [tup, R', perm, moveToFrontPerm_succ]
  have hInj : Function.Injective tup := by
    rw [hperm_eq]; exact R.2.1.injective.comp perm.injective
  have hpair : ∀ hI : Function.Injective tup,
      (Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm ⟨tup, hI⟩ =
        (⟨R.1, R.2.1⟩, perm) := fun hI ↦
    strictMonoProdPerm_symm_eq hI ⟨R.1, R.2.1⟩ perm hperm_eq
  ext1
  · apply Subtype.ext; have h := congrArg (fun q ↦ q.1.1) (hpair hInj); exact h
  · apply Fin.ext
    have hidx : ∀ hI hcard hm,
        (((Finset.univ.filter fun j : Fin (K + 1) ↦
          (((Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm
            ⟨tup, hI⟩).1.1 j).box ∈ S).orderIsoOfFin hcard).symm
          ⟨((Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm
            ⟨tup, hI⟩).2 0, hm⟩).val = i.val := fun hI hcard hm ↦ by
      have hm_eq := hpair hI
      have hj : ((Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm
          ⟨tup, hI⟩).2 0 = j₀ := by rw [hm_eq]; exact moveToFrontPerm_zero j₀
      have hcard' : s.card = k + 1 := R.2.2
      have hiso : ∀ (s₁ s₂ : Finset (Fin (K + 1))) (hs : s₁ = s₂)
          (hc₁ : s₁.card = k + 1) (hc₂ : s₂.card = k + 1)
          (x₁ : s₁) (x₂ : s₂) (hx : x₁.1 = x₂.1),
          ((s₁.orderIsoOfFin hc₁).symm x₁).val = ((s₂.orderIsoOfFin hc₂).symm x₂).val := by
        rintro s₁ s₂ rfl hc₁ hc₂ ⟨x₁, h1⟩ ⟨x₂, h2⟩ rfl; rfl
      have hs_eq : Finset.univ.filter (fun j ↦
          (((Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm
            ⟨tup, hI⟩).1.1 j).box ∈ S) = s := by
        rw [hm_eq]
      rw [hiso _ s hs_eq hcard hcard' _ ⟨j₀, Finset.orderEmbOfFin_mem s hcard' i⟩ hj]
      exact congrArg Fin.val ((s.orderIsoOfFin hcard').symm_apply_apply i)
    exact hidx _ _ _

private lemma sliceSplit_right_inv {n K k : ℕ} (S : Finset (Fin n))
    (p : {p : SliceInS S × SliceDom n K S k // p.1.1 ∉ Set.range p.2.1}) :
    sliceSplitToFun S (sliceSplitInvFun S p) = p := by
  rcases p with ⟨⟨w, R'⟩, hnot⟩
  apply Subtype.ext
  dsimp only [sliceSplitToFun, sliceSplitInvFun]
  let tup : Fin (K + 1) → WaveletMode n := Fin.cons w.1 R'.1
  have hInj : Function.Injective tup := cons_injective_of_notMem R'.2.1.injective hnot
  let sp := (Matrix.strictMonoProdPermEquivInjective (K + 1) (WaveletMode n)).symm ⟨tup, hInj⟩
  have hp_eq : tup = sp.1.1 ∘ sp.2 := strictMonoProdPerm_apply_symm hInj
  let s := Finset.univ.filter fun j : Fin (K + 1) ↦ (sp.1.1 j).box ∈ S
  let j₀ : Fin (K + 1) := sp.2 0
  have hj₀_val : sp.1.1 j₀ = w.1 := by
    have h := congrFun hp_eq 0; simpa [tup, j₀] using h.symm
  have hj₀_mem : j₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_val ▸ w.2⟩
  have hcard : s.card = k + 1 := sliceSplit_inv_card S w R' hInj
  let q₂ : Fin (k + 1) := (s.orderIsoOfFin hcard).symm ⟨j₀, hj₀_mem⟩
  have hemb : s.orderEmbOfFin hcard q₂ = j₀ :=
    congrArg Subtype.val ((s.orderIsoOfFin hcard).apply_symm_apply ⟨j₀, hj₀_mem⟩)
  change (⟨sp.1.1 (s.orderEmbOfFin hcard q₂), _⟩,
      ⟨fun l ↦ sp.1.1 ((s.orderEmbOfFin hcard q₂).succAbove l), _⟩) = (w, R')
  apply Prod.ext
  · apply Subtype.ext; exact (congrArg sp.1.1 hemb).trans hj₀_val
  · apply Subtype.ext
    have himg_eq : Finset.univ.image (fun l : Fin K ↦ sp.1.1 (j₀.succAbove l)) =
        Finset.univ.image R'.1 := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, rfl⟩
        set a : Fin (K + 1) := sp.2.symm (j₀.succAbove l)
        have ha_eq : tup a = sp.1.1 (j₀.succAbove l) := by simp [hp_eq, a]
        rw [← ha_eq]
        have ha_ne : a ≠ 0 := fun h0 ↦ by
          have hpa : sp.2 a = j₀ := by simp [h0, j₀]
          have hpa' : sp.2 a = j₀.succAbove l := by simp [a]
          exact Fin.succAbove_ne j₀ l (hpa'.symm.trans hpa)
        obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.mpr ha_ne
        exact ⟨l', by simp [tup, ← hl']⟩
      · rintro ⟨l, rfl⟩
        set j : Fin (K + 1) := sp.2 l.succ
        have hj_ne : j ≠ j₀ := fun h ↦ Fin.succ_ne_zero l (sp.2.injective h)
        obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hj_ne
        exact ⟨l', by have h := congrFun hp_eq l.succ; simpa [tup, j, hl'] using h.symm⟩
    have hcard' : (Finset.univ.image R'.1).card = K := by
      rw [Finset.card_image_of_injective _ R'.2.1.injective, Finset.card_fin]
    have hmono_lhs : StrictMono (fun l : Fin K ↦ sp.1.1 (j₀.succAbove l)) :=
      strictMono_succAbove_comp sp.1.2 j₀
    change (fun l : Fin K ↦ sp.1.1 ((s.orderEmbOfFin hcard q₂).succAbove l)) = R'.1
    simp only [hemb]
    exact funext fun l ↦
      (congrFun (Finset.orderEmbOfFin_unique hcard'
        (fun i ↦ himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hmono_lhs) l).trans
      (congrFun (Finset.orderEmbOfFin_unique hcard'
        (fun i ↦ Finset.mem_image_of_mem R'.1 (Finset.mem_univ i)) R'.2.1) l).symm

private def sliceSplitEquiv {n K k : ℕ} (S : Finset (Fin n)) :
    SliceDom n (K + 1) S (k + 1) × Fin (k + 1) ≃
      {p : SliceInS S × SliceDom n K S k // p.1.1 ∉ Set.range p.2.1} where
  toFun := sliceSplitToFun S
  invFun := sliceSplitInvFun S
  left_inv := sliceSplit_left_inv S
  right_inv := sliceSplit_right_inv S

private lemma rdmTerm_sliceSplit {n M₁ N k : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    (hLe : M₁ ≤ N) (hSub : N - M₁ = N - (M₁ + 1) + 1)
    (x y : Fin M₁ → WaveletMode n) (q : SliceDom n (N - (M₁ + 1) + 1) S (k + 1) × Fin (k + 1)) :
    let p := (sliceSplitEquiv S q).1
    rdmTerm Ψ hLe x y ((Fin.cons p.1.1 p.2.1) ∘ Fin.cast hSub) =
      rdmTerm Ψ hLe x y (q.1.1 ∘ Fin.cast hSub) := by
  intro p
  rcases q with ⟨R, i⟩
  set s := Finset.univ.filter fun j : Fin (N - (M₁ + 1) + 1) ↦ (R.1 j).box ∈ S
  set j₀ : Fin (N - (M₁ + 1) + 1) := s.orderEmbOfFin R.2.2 i
  let tup : Fin (N - (M₁ + 1) + 1) → WaveletMode n :=
    Fin.cons (R.1 j₀) (fun l ↦ R.1 (j₀.succAbove l))
  have hp_eq : Fin.cons p.1.1 p.2.1 = tup := rfl
  let perm : Equiv.Perm (Fin (N - M₁)) :=
    (finCongr hSub).trans ((moveToFrontPerm j₀).trans (finCongr hSub.symm))
  have hperm_eq : tup ∘ Fin.cast hSub = (R.1 ∘ Fin.cast hSub) ∘ perm := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply]
    have hp_val : perm a = Fin.cast hSub.symm (moveToFrontPerm j₀ (Fin.cast hSub a)) := rfl
    rw [hp_val, Fin.cast_cast, Fin.cast_refl, id_eq]
    cases ha : Fin.cast hSub a using Fin.cases with
    | zero => simp [tup, moveToFrontPerm_zero]
    | succ l => simp [tup, moveToFrontPerm_succ]
  rw [hp_eq, hperm_eq, rdmTerm_comp_perm]

private lemma summable_norm_cons_sliceSplit {n M₁ N k : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) (hLe : M₁ ≤ N) (hSub : N - M₁ = N - (M₁ + 1) + 1)
    (x y : Fin M₁ → WaveletMode n) :
    Summable fun p : SliceInS S × SliceDom n (N - (M₁ + 1)) S k ↦
      ‖rdmTerm Ψ hLe x y ((Fin.cons p.1.1 p.2.1) ∘ Fin.cast hSub)‖ := by
  let DomR := SliceDom n (N - (M₁ + 1) + 1) S (k + 1)
  let DomR' := SliceDom n (N - (M₁ + 1)) S k
  let F : SliceInS S × DomR' → ℂ := fun p ↦
    rdmTerm Ψ hLe x y ((Fin.cons p.1.1 p.2.1) ∘ Fin.cast hSub)
  let Good : Set (SliceInS S × DomR') := {p | p.1.1 ∉ Set.range p.2.1}
  let castR : DomR → {R : Fin (N - M₁) → WaveletMode n // StrictMono R} := fun R ↦
    ⟨R.1 ∘ Fin.cast hSub, R.2.1.comp (fun _ _ h ↦ h)⟩
  have hcast_inj : Function.Injective castR := fun a b hab ↦ Subtype.ext (funext fun u ↦ by
    have h := congrFun (congrArg Subtype.val hab) (Fin.cast hSub.symm u)
    simpa [castR] using h)
  have hProd_norm : Summable fun q : DomR × Fin (k + 1) ↦ ‖rdmTerm Ψ hLe x y (castR q.1).1‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ((summable_norm_rdmTerm Ψ hLe x y).comp_injective hcast_inj).mul_left _
  have hGood_norm : Summable fun p : Good ↦ ‖F p.1‖ :=
    ((sliceSplitEquiv S).summable_iff).mp (hProd_norm.congr fun q ↦ by
      rw [← rdmTerm_sliceSplit S Ψ hLe hSub x y q]; rfl)
  have hF_zero : ∀ p : SliceInS S × DomR', p ∉ Good → F p = 0 := fun ⟨w, R'⟩ hnot ↦ by
    change ¬ w.1 ∉ Set.range R'.1 at hnot
    rw [not_not] at hnot
    obtain ⟨l, hl⟩ := hnot
    let tup : Fin (N - (M₁ + 1) + 1) → WaveletMode n := Fin.cons w.1 R'.1
    have hni : ¬ Function.Injective (tup ∘ Fin.cast hSub) := fun hinj ↦ by
      have harg : (tup ∘ Fin.cast hSub) (Fin.cast hSub.symm 0) =
          (tup ∘ Fin.cast hSub) (Fin.cast hSub.symm l.succ) := by
        simp [tup, hl]
      have h0 := congrArg (Fin.cast hSub) (hinj harg)
      exact Fin.succ_ne_zero l (by simpa using h0.symm)
    have hni_x : ¬ Function.Injective (appendModes hLe x (tup ∘ Fin.cast hSub)) :=
      fun h ↦ hni ((appendModes_injective_iff hLe x _).mp h).2.1
    change rdmTerm Ψ hLe x y (tup ∘ Fin.cast hSub) = 0
    rw [rdmTerm_def, slaterModeVec_eq_zero_of_not_injective hni_x, inner_zero_left, zero_mul]
  have hGood_ind : Summable (Good.indicator fun p : SliceInS S × DomR' ↦ ‖F p‖) :=
    (summable_subtype_iff_indicator (s := Good) (f := fun p ↦ ‖F p‖)).mp hGood_norm
  exact hGood_ind.congr fun p ↦ by
    change Good.indicator (fun p ↦ ‖F p‖) p = ‖F p‖
    by_cases hp : p ∈ Good
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, hF_zero p hp, norm_zero]

/-! ### 2. Mode-Contraction Superoperator `T[ρ]` and Exact Inversion (`Eqs. 592, 596, 600`) -/

/-- Mode-contraction superoperator `T[ρ]` (`Eq. 592`) for a box subset `S : Finset (Fin n)`:
`T[ρ](x, y) = ∑'_{w : w.box ∈ S} ρ(w :: x, w :: y)`. -/
def modeContractOp {n : ℕ} (S : Finset (Fin n))
    (ρ : ∀ {M₁ M₂ : ℕ}, (Fin M₁ → WaveletMode n) → (Fin M₂ → WaveletMode n) → ℂ)
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ :=
  ∑' w : {w : WaveletMode n // w.box ∈ S}, ρ (Fin.cons w.1 x) (Fin.cons w.1 y)

theorem modeContractOp_def {n : ℕ} (S : Finset (Fin n))
    (ρ : ∀ {M₁ M₂ : ℕ}, (Fin M₁ → WaveletMode n) → (Fin M₂ → WaveletMode n) → ℂ)
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    modeContractOp S ρ x y =
      ∑' w : {w : WaveletMode n // w.box ∈ S}, ρ (Fin.cons w.1 x) (Fin.cons w.1 y) := by rfl

/-- Ambient `k`-in-`S` slice of `cumulativeRDMState S Ψ`: sums `rdmTerm Ψ` over strictly
increasing ambient tuples `R` having exactly `k` modes inside `S`. -/
def cumulativeRDMSlice {n N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N) (k : ℕ)
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ := by
  classical
  exact if h : M₁ = M₂ ∧ M₁ + k ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S) then
    ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧
      (Finset.univ.filter fun j ↦ (R j).box ∈ S).card = k},
      rdmTerm Ψ (by omega) x (y ∘ Fin.cast h.1) R.1
  else 0

private lemma modeContractOp_cumulativeRDMSlice {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) (k : ℕ) {M₁ M₂ : ℕ}
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    modeContractOp S (cumulativeRDMSlice S Ψ k) x y =
      ((k + 1 : ℕ) : ℂ) * cumulativeRDMSlice S Ψ (k + 1) x y := by
  classical
  rw [modeContractOp_def]
  by_cases hcond : M₁ = M₂ ∧ M₁ + (k + 1) ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S)
  · rcases hcond with ⟨rfl, hLe1, hx, hy⟩
    have hLe : M₁ ≤ N := by omega
    have hLe' : M₁ + 1 ≤ N := by omega
    have hSub : N - M₁ = N - (M₁ + 1) + 1 := by omega
    have hLHS : ∀ w : SliceInS S,
        cumulativeRDMSlice S Ψ k (Fin.cons w.1 x) (Fin.cons w.1 y) =
          ∑' R' : SliceDom n (N - (M₁ + 1)) S k,
            rdmTerm Ψ hLe x y ((Fin.cons w.1 R'.1) ∘ Fin.cast hSub) := by
      intro w
      let x' : Fin (M₁ + 1) → WaveletMode n := Fin.cons w.1 x
      let y' : Fin (M₁ + 1) → WaveletMode n := Fin.cons w.1 y
      have hxw : ∀ i : Fin (M₁ + 1), (x' i).box ∈ S := fun i ↦ by
        cases i using Fin.cases with
        | zero => exact w.2
        | succ i => exact hx i
      have hyw : ∀ i : Fin (M₁ + 1), (y' i).box ∈ S := fun i ↦ by
        cases i using Fin.cases with
        | zero => exact w.2
        | succ i => exact hy i
      have hC : M₁ + 1 = M₁ + 1 ∧ M₁ + 1 + k ≤ N ∧
          (∀ i, (x' i).box ∈ S) ∧ (∀ i, (y' i).box ∈ S) := ⟨rfl, by omega, hxw, hyw⟩
      change cumulativeRDMSlice S Ψ k x' y' = _
      unfold cumulativeRDMSlice
      rw [dite_eq_left hC]
      exact tsum_congr fun R' ↦ by simpa using rdmTerm_cons_eq Ψ hLe' w.1 x y R'.1
    simp_rw [hLHS]
    unfold cumulativeRDMSlice
    rw [dite_eq_left ⟨rfl, hLe1, hx, hy⟩]
    let DomR := SliceDom n (N - (M₁ + 1) + 1) S (k + 1)
    let DomR' := SliceDom n (N - (M₁ + 1)) S k
    let castEquiv : DomR ≃ SliceDom n (N - M₁) S (k + 1) :=
      { toFun := fun R ↦ ⟨R.1 ∘ Fin.cast hSub, R.2.1.comp (fun _ _ h ↦ h), by
          have hc : (Finset.univ.filter fun j : Fin (N - (M₁ + 1) + 1) ↦ (R.1 j).box ∈ S).card =
              (Finset.univ.filter fun j : Fin (N - M₁) ↦
                (R.1 (Fin.cast hSub j)).box ∈ S).card :=
            Finset.card_bij (fun j _ ↦ Fin.cast hSub.symm j)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j hj ↦ ⟨Fin.cast hSub j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hj).2⟩, by simp⟩)
          exact hc.symm.trans R.2.2⟩
        invFun := fun R ↦ ⟨R.1 ∘ Fin.cast hSub.symm, R.2.1.comp (fun _ _ h ↦ h), by
          have hc : (Finset.univ.filter fun j : Fin (N - M₁) ↦ (R.1 j).box ∈ S).card =
              (Finset.univ.filter fun j : Fin (N - (M₁ + 1) + 1) ↦
                (R.1 (Fin.cast hSub.symm j)).box ∈ S).card :=
            Finset.card_bij (fun j _ ↦ Fin.cast hSub j)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j hj ↦ ⟨Fin.cast hSub.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hj).2⟩, by simp⟩)
          exact hc.symm.trans R.2.2⟩
        left_inv := fun R ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun R ↦ Subtype.ext (funext fun i ↦ by simp) }
    rw [← castEquiv.tsum_eq]
    let F : SliceInS S × DomR' → ℂ := fun p ↦
      rdmTerm Ψ hLe x y ((Fin.cons p.1.1 p.2.1) ∘ Fin.cast hSub)
    let Good : Set (SliceInS S × DomR') := {p | p.1.1 ∉ Set.range p.2.1}
    have hAll : Summable F := (summable_norm_cons_sliceSplit S Ψ hLe hSub x y).of_norm
    have hProd : Summable fun q : DomR × Fin (k + 1) ↦ rdmTerm Ψ hLe x y (q.1.1 ∘ Fin.cast hSub) :=
      ((sliceSplitEquiv S).summable_iff.mpr (hAll.comp_injective
        (Subtype.coe_injective : Function.Injective (Subtype.val : Good → _)))).congr
        fun q ↦ by
          change F ((sliceSplitEquiv S q).1) = _
          exact rdmTerm_sliceSplit S Ψ hLe hSub x y q
    have hF_zero : ∀ p : SliceInS S × DomR', p ∉ Good → F p = 0 := fun ⟨w, R'⟩ hnot ↦ by
      change ¬ w.1 ∉ Set.range R'.1 at hnot
      rw [not_not] at hnot
      obtain ⟨l, hl⟩ := hnot
      let tup : Fin (N - (M₁ + 1) + 1) → WaveletMode n := Fin.cons w.1 R'.1
      have hni : ¬ Function.Injective (tup ∘ Fin.cast hSub) := fun hinj ↦ by
        have harg : (tup ∘ Fin.cast hSub) (Fin.cast hSub.symm 0) =
            (tup ∘ Fin.cast hSub) (Fin.cast hSub.symm l.succ) := by
          simp [tup, hl]
        have h0 := congrArg (Fin.cast hSub) (hinj harg)
        exact Fin.succ_ne_zero l (by simpa using h0.symm)
      have hni_x : ¬ Function.Injective (appendModes hLe x (tup ∘ Fin.cast hSub)) :=
        fun h ↦ hni ((appendModes_injective_iff hLe x _).mp h).2.1
      change rdmTerm Ψ hLe x y (tup ∘ Fin.cast hSub) = 0
      rw [rdmTerm_def, slaterModeVec_eq_zero_of_not_injective hni_x, inner_zero_left, zero_mul]
    rw [← hAll.tsum_prod, ← tsum_subtype_eq_of_support_subset (s := Good)
        (fun p hp ↦ by by_contra h; exact hp (hF_zero p h))]
    have hsplit_tsum :
        (∑' x : {p : SliceInS S × DomR' // p.1.1 ∉ Set.range p.2.1}, F x.1) =
          ∑' q : DomR × Fin (k + 1), rdmTerm Ψ hLe x y (q.1.1 ∘ Fin.cast hSub) := by
      rw [← (sliceSplitEquiv S).tsum_eq (fun p ↦ F p.1)]
      exact tsum_congr fun q ↦ rdmTerm_sliceSplit S Ψ hLe hSub x y q
    change (∑' x : {p : SliceInS S × DomR' // p.1.1 ∉ Set.range p.2.1}, F x.1) = _
    rw [hsplit_tsum, hProd.tsum_prod]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      tsum_mul_left]
    rfl
  · have hzero : ∀ w : SliceInS S,
        cumulativeRDMSlice S Ψ k (Fin.cons w.1 x) (Fin.cons w.1 y) = 0 := fun w ↦ by
      unfold cumulativeRDMSlice
      rw [dite_eq_right]
      rintro ⟨h1, h2, h3, h4⟩
      exact hcond ⟨Nat.succ.inj h1, by omega, fun i ↦ by simpa using h3 i.succ,
        fun i ↦ by simpa using h4 i.succ⟩
    simp_rw [hzero, tsum_zero]
    unfold cumulativeRDMSlice
    rw [dite_eq_right hcond, mul_zero]

theorem cumulativeRDMSlice_zero {n N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    cumulativeRDMSlice S Ψ 0 x y = reducedDensityMatState S Ψ x y := by
  classical
  by_cases h : M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S)
  · unfold cumulativeRDMSlice
    rw [dite_eq_left ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩,
      reducedDensityMatState_eq_tsum_of_cond S Ψ h]
    let e : {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧
        (Finset.univ.filter fun j ↦ (R j).box ∈ S).card = 0} ≃
        {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ∉ S} :=
      { toFun := fun R ↦ ⟨R.1, R.2.1, fun j hj ↦ by
          have hempty := Finset.card_eq_zero.mp R.2.2
          have hmem : j ∈ Finset.univ.filter fun j ↦ (R.1 j).box ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hempty] at hmem; exact Finset.notMem_empty j hmem⟩
        invFun := fun R ↦ ⟨R.1, R.2.1, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun j _ ↦ R.2.2 j)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun R ↦ rdmTerm Ψ h.2.1 x (y ∘ Fin.cast h.1) R.1)
  · unfold cumulativeRDMSlice
    rw [dite_eq_right (fun h' ↦ h ⟨h'.1, by omega, h'.2.2.1, h'.2.2.2⟩),
      reducedDensityMatState_eq_zero_of_not S Ψ h]

/-- Iterated mode-contraction on `reducedDensityMatState`: `(T^k[ρ_S])(x, y) = k! * slice_k(x, y)`
(and vanishes for `M + k > N`). -/
theorem modeContractOp_iterate_reducedDensityMatState {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) (k : ℕ) {M₁ M₂ : ℕ}
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (modeContractOp S)^[k] (reducedDensityMatState S Ψ) x y =
      (k.factorial : ℂ) * cumulativeRDMSlice S Ψ k x y := by
  induction k generalizing M₁ M₂ with
  | zero => simp [cumulativeRDMSlice_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', modeContractOp_def]
    simp_rw [ih, tsum_mul_left, ← modeContractOp_def, modeContractOp_cumulativeRDMSlice,
      Nat.factorial_succ, Nat.cast_mul]
    ring

theorem modeContractOp_iterate_reducedDensityMatState_eq_zero_of_gt {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {k M₁ M₂ : ℕ} (hgt : N < M₁ + k)
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (modeContractOp S)^[k] (reducedDensityMatState S Ψ) x y = 0 := by
  rw [modeContractOp_iterate_reducedDensityMatState]
  unfold cumulativeRDMSlice
  rw [dite_eq_right (fun h ↦ by omega), mul_zero]

private lemma cumulativeRDMState_eq_sum_slices {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ}
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    cumulativeRDMState S Ψ x y =
      ∑ k ∈ Finset.range (N - M₁ + 1), cumulativeRDMSlice S Ψ k x y := by
  classical
  by_cases h : M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S)
  · rcases h with ⟨rfl, hLe, hx, hy⟩
    rw [cumulativeRDMState_eq_tsum S Ψ hLe hx hy]
    have hslice (k : ℕ) (hk : k ∈ Finset.range (N - M₁ + 1)) :
        cumulativeRDMSlice S Ψ k x y =
          ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧
            (Finset.univ.filter fun j ↦ (R j).box ∈ S).card = k}, rdmTerm Ψ hLe x y R.1 := by
      unfold cumulativeRDMSlice
      have hk' : k ≤ N - M₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [dite_eq_left ⟨rfl, by omega, hx, hy⟩]; rfl
    rw [Finset.sum_congr rfl hslice, ← Fin.sum_univ_eq_sum_range]
    let c : {R : Fin (N - M₁) → WaveletMode n // StrictMono R} → Fin (N - M₁ + 1) :=
      fun R ↦ ⟨(Finset.univ.filter fun j ↦ (R.1 j).box ∈ S).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
    let g : Fin (N - M₁ + 1) → {R : Fin (N - M₁) → WaveletMode n // StrictMono R} → ℂ :=
      fun k R ↦ if c R = k then rdmTerm Ψ hLe x y R.1 else 0
    have hg_sum (k : Fin (N - M₁ + 1)) : Summable (g k) :=
      (summable_norm_rdmTerm Ψ hLe x y).of_norm_bounded fun R ↦ by
        dsimp [g]; split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
    have hpart : (∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R},
        rdmTerm Ψ hLe x y R.1) =
        ∑ k : Fin (N - M₁ + 1),
          ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R}, g k R := by
      rw [← Summable.tsum_finsetSum (s := Finset.univ) fun k _ ↦ hg_sum k]
      refine tsum_congr fun R ↦ ?_
      simp [g]
    rw [hpart]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let fiberEquiv :
        {R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R} // c R = k} ≃
        {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧
          (Finset.univ.filter fun j ↦ (R j).box ∈ S).card = k.val} :=
      { toFun := fun R ↦ ⟨R.1.1, R.1.2, congrArg Fin.val R.2⟩
        invFun := fun R ↦ ⟨⟨R.1, R.2.1⟩, Fin.ext R.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hg_ind : g k = ({R | c R = k} : Set _).indicator (fun R ↦ rdmTerm Ψ hLe x y R.1) :=
      funext fun R ↦ by dsimp [g]; by_cases hc : c R = k <;> simp [hc]
    rw [hg_ind, ← tsum_subtype ({R | c R = k} : Set _) (fun R ↦ rdmTerm Ψ hLe x y R.1)]
    exact fiberEquiv.tsum_eq fun R ↦ rdmTerm Ψ hLe x y R.1
  · rw [cumulativeRDMState_eq_zero_of_not S Ψ h]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    unfold cumulativeRDMSlice
    rw [dite_eq_right (fun h' ↦ h ⟨h'.1, by omega, h'.2.2.1, h'.2.2.2⟩)]

/-- **Exponential relation (`Eq. 596`)**: `∑' k, (k!)⁻¹ T^k[ρ_S] = ρ_S^{cumul}` for any Slater
state `Ψ` and any box subset `S : Finset (Fin n)`. -/
theorem tsum_modeContractOp_reducedDensityMatState {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ}
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (modeContractOp S)^[k] (reducedDensityMatState S Ψ) x y) =
      cumulativeRDMState S Ψ x y := by
  have hterm (k : ℕ) : ((k.factorial : ℂ)⁻¹) *
      (modeContractOp S)^[k] (reducedDensityMatState S Ψ) x y =
      cumulativeRDMSlice S Ψ k x y := by
    rw [modeContractOp_iterate_reducedDensityMatState, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (N - M₁ + 1)) fun k hk ↦ by
    have hk' : N - M₁ < k := by rw [Finset.mem_range] at hk; omega
    unfold cumulativeRDMSlice; rw [dite_eq_right fun h ↦ by omega]]
  exact (cumulativeRDMState_eq_sum_slices S Ψ x y).symm

/-- **Exponential relation (`Eq. 596`)** for `U^{∧ N} |α₀⟩`. -/
theorem tsum_modeContractOp_reducedDensityMat {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (modeContractOp S)^[k] (reducedDensityMat S U α₀) x y) =
      cumulativeRDM S U α₀ x y := by
  rw [reducedDensityMat_fun_eq, cumulativeRDM_def]
  exact tsum_modeContractOp_reducedDensityMatState S _ x y

private lemma modeContractOp_iterate_cumulativeRDMState {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) (j : ℕ) {M₁ M₂ : ℕ}
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (modeContractOp S)^[j] (cumulativeRDMState S Ψ) x y =
      ∑ m ∈ Finset.range (N - M₁ + 1),
        ((j.factorial : ℂ) * ((m + j).choose j : ℂ)) * cumulativeRDMSlice S Ψ (m + j) x y := by
  induction j generalizing M₁ M₂ with
  | zero =>
    simpa using cumulativeRDMState_eq_sum_slices S Ψ x y
  | succ j ih =>
    rw [Function.iterate_succ_apply', modeContractOp_def]
    simp_rw [ih]
    have hsum_term (m : ℕ) :
        Summable fun w : SliceInS S ↦
          ((j.factorial : ℂ) * ((m + j).choose j : ℂ)) *
            cumulativeRDMSlice S Ψ (m + j) (Fin.cons w.1 x) (Fin.cons w.1 y) := by
      refine Summable.mul_left _ ?_
      classical
      by_cases hcond : M₁ = M₂ ∧ M₁ + (m + j + 1) ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S)
      · rcases hcond with ⟨rfl, hLe1, hx, hy⟩
        have hLe : M₁ ≤ N := by omega
        have hLe' : M₁ + 1 ≤ N := by omega
        have hSub : N - M₁ = N - (M₁ + 1) + 1 := by omega
        have hval (w : SliceInS S) :
            cumulativeRDMSlice S Ψ (m + j) (Fin.cons w.1 x) (Fin.cons w.1 y) =
              ∑' R' : SliceDom n (N - (M₁ + 1)) S (m + j),
                rdmTerm Ψ hLe x y ((Fin.cons w.1 R'.1) ∘ Fin.cast hSub) := by
          let x' : Fin (M₁ + 1) → WaveletMode n := Fin.cons w.1 x
          let y' : Fin (M₁ + 1) → WaveletMode n := Fin.cons w.1 y
          have hxw : ∀ i : Fin (M₁ + 1), (x' i).box ∈ S := fun i ↦ by
            cases i using Fin.cases with
            | zero => exact w.2
            | succ i => exact hx i
          have hyw : ∀ i : Fin (M₁ + 1), (y' i).box ∈ S := fun i ↦ by
            cases i using Fin.cases with
            | zero => exact w.2
            | succ i => exact hy i
          have hC : M₁ + 1 = M₁ + 1 ∧ M₁ + 1 + (m + j) ≤ N ∧
              (∀ i, (x' i).box ∈ S) ∧ (∀ i, (y' i).box ∈ S) := ⟨rfl, by omega, hxw, hyw⟩
          change cumulativeRDMSlice S Ψ (m + j) x' y' = _
          unfold cumulativeRDMSlice
          rw [dite_eq_left hC]
          exact tsum_congr fun R' ↦ by simpa using rdmTerm_cons_eq Ψ hLe' w.1 x y R'.1
        simp_rw [hval]
        have hNorm := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
          (summable_norm_cons_sliceSplit (k := m + j) S Ψ hLe hSub x y)
        refine Summable.of_norm_bounded hNorm.2 fun w ↦ norm_tsum_le_tsum_norm (hNorm.1 w)
      · refine summable_zero.congr fun w ↦ ?_
        unfold cumulativeRDMSlice
        rw [dite_eq_right]
        rintro ⟨h1, h2, h3, h4⟩
        exact hcond ⟨Nat.succ.inj h1, by omega, fun i ↦ by simpa using h3 i.succ,
          fun i ↦ by simpa using h4 i.succ⟩
    rw [Summable.tsum_finsetSum fun m _ ↦ hsum_term m]
    simp_rw [tsum_mul_left, ← modeContractOp_def, modeContractOp_cumulativeRDMSlice]
    have hbin (m : ℕ) : ((j + 1).factorial : ℂ) * ((m + (j + 1)).choose (j + 1) : ℂ) =
        ((j.factorial : ℂ) * ((m + j).choose j : ℂ)) * ((m + j + 1 : ℕ) : ℂ) := by
      have hnat : (j + 1).factorial * (m + (j + 1)).choose (j + 1) =
          j.factorial * (m + j).choose j * (m + j + 1) := by
        have h1 : m + (j + 1) = m + j + 1 := by omega
        have h2 : (m + j + 1) * (m + j).choose j = (m + j + 1).choose (j + 1) * (j + 1) :=
          Nat.add_one_mul_choose_eq (m + j) j
        rw [Nat.factorial_succ, h1]
        nlinarith
      exact_mod_cast hnat
    have hcongr : (∑ m ∈ Finset.range (N - (M₁ + 1) + 1),
          ((j.factorial : ℂ) * ((m + j).choose j : ℂ)) *
            (((m + j + 1 : ℕ) : ℂ) * cumulativeRDMSlice S Ψ (m + j + 1) x y)) =
        ∑ m ∈ Finset.range (N - (M₁ + 1) + 1),
          ((j + 1).factorial : ℂ) * ((m + (j + 1)).choose (j + 1) : ℂ) *
            cumulativeRDMSlice S Ψ (m + (j + 1)) x y := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← hbin m, show m + (j + 1) = m + j + 1 by omega]
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm hnot
    have hgt : N < M₁ + (m + (j + 1)) := by omega
    unfold cumulativeRDMSlice
    rw [dite_eq_right fun h ↦ by omega, mul_zero]

/-- **Alternating inversion (`Eq. 600`)**: `∑' k, (-1)^k (k!)⁻¹ T^k[ρ_S^{cumul}] = ρ_S`. -/
theorem tsum_alt_modeContractOp_cumulativeRDMState {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ}
    (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * ((k.factorial : ℂ)⁻¹) *
        (modeContractOp S)^[k] (cumulativeRDMState S Ψ) x y) =
      reducedDensityMatState S Ψ x y := by
  have hterm (k : ℕ) : (-1 : ℂ) ^ k * ((k.factorial : ℂ)⁻¹) *
      (modeContractOp S)^[k] (cumulativeRDMState S Ψ) x y =
      ∑ m ∈ Finset.range (N - M₁ + 1),
        (-1 : ℂ) ^ k * ((m + k).choose k : ℂ) * cumulativeRDMSlice S Ψ (m + k) x y := by
    rw [modeContractOp_iterate_cumulativeRDMState, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (N - M₁ + 1)) fun k hk ↦ by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hk' : N - M₁ < k := by rw [Finset.mem_range] at hk; omega
    have h0 : cumulativeRDMSlice S Ψ (m + k) x y = 0 := by
      unfold cumulativeRDMSlice; rw [dite_eq_right fun h ↦ by omega]
    rw [h0, mul_zero]]
  have hreidx :
      (∑ k ∈ Finset.range (N - M₁ + 1), ∑ m ∈ Finset.range (N - M₁ + 1),
        (-1 : ℂ) ^ k * ((m + k).choose k : ℂ) * cumulativeRDMSlice S Ψ (m + k) x y) =
      ∑ s ∈ Finset.range (N - M₁ + 1),
        (∑ k ∈ Finset.range (s + 1), (-1 : ℂ) ^ k * (s.choose k : ℂ)) *
          cumulativeRDMSlice S Ψ s x y := by
    simp_rw [Finset.sum_mul]
    have hsplit (k : ℕ) (hk : k ∈ Finset.range (N - M₁ + 1)) :
        (∑ m ∈ Finset.range (N - M₁ + 1),
          (-1 : ℂ) ^ k * ((m + k).choose k : ℂ) * cumulativeRDMSlice S Ψ (m + k) x y) =
        ∑ s ∈ Finset.range (N - M₁ + 1),
          if k ≤ s then
            (-1 : ℂ) ^ k * (s.choose k : ℂ) * cumulativeRDMSlice S Ψ s x y
          else 0 := by
      have hdrop : (∑ m ∈ Finset.range (N - M₁ + 1),
          (-1 : ℂ) ^ k * ((m + k).choose k : ℂ) * cumulativeRDMSlice S Ψ (m + k) x y) =
          ∑ m ∈ Finset.range (N - M₁ + 1 - k),
            (-1 : ℂ) ^ k * ((m + k).choose k : ℂ) * cumulativeRDMSlice S Ψ (m + k) x y := by
        symm; refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun m hm hnot ↦ ?_
        rw [Finset.mem_range] at hm hnot
        have h0 : cumulativeRDMSlice S Ψ (m + k) x y = 0 := by
          unfold cumulativeRDMSlice; rw [dite_eq_right fun h ↦ by omega]
        rw [h0, mul_zero]
      rw [hdrop, ← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ m + k) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
      · rw [Finset.mem_filter, Finset.mem_range] at hs
        exact ⟨s - k, Finset.mem_range.mpr (by omega), by omega⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.filter (fun k ↦ k ≤ s) (Finset.range (N - M₁ + 1)) =
        Finset.range (s + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      have hs' := Finset.mem_range.mp hs; omega
    rw [hfilt]
  rw [hreidx]
  have halt (s : ℕ) : (∑ k ∈ Finset.range (s + 1), (-1 : ℂ) ^ k * (s.choose k : ℂ)) =
      if s = 0 then 1 else 0 := by
    have hZ := Int.alternating_sum_range_choose_of_ne (n := s)
    by_cases hs : s = 0
    · subst hs; simp
    · simp only [hs, ↓reduceIte]
      have hcast := congrArg (fun z : ℤ ↦ (z : ℂ)) (hZ hs)
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, Int.cast_zero] using hcast
  simp_rw [halt]
  rw [Finset.sum_eq_single 0 (fun s _ hs ↦ by simp [hs]) (fun h0 ↦ by simp at h0)]
  simp [cumulativeRDMSlice_zero]

/-- **Alternating inversion (`Eq. 600`)** for `U^{∧ N} |α₀⟩`. -/
theorem tsum_alt_modeContractOp_cumulativeRDM {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * ((k.factorial : ℂ)⁻¹) *
        (modeContractOp S)^[k] (cumulativeRDM S U α₀) x y) =
      reducedDensityMat S U α₀ x y := by
  rw [cumulativeRDM_fun_eq, reducedDensityMat_def]
  exact tsum_alt_modeContractOp_cumulativeRDMState S _ x y

end Papers.arxiv_2303_17494

end
