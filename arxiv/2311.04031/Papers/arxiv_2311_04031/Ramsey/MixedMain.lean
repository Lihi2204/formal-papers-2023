module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Ramsey.MixedUnitCoeffs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramsey Quantifier Elimination in Mixed LIRA (`thm:mixed-main`, `thm:mixed-rational-main`)

This module proves the semantic equivalence of `elimRamseyLIRA` (constructed in
`Ramsey/MixedUnitCoeffs.lean`) uniformly over `ℝ` and `ℚ` (`main.tex:1741-1809`):

* `Papers.arxiv_2311_04031.elimRamseyLIRA_sat_iff_of_lra`: uniform equivalence over any ordered
  floor field `K` satisfying LRA Ramsey elimination.
* `Papers.arxiv_2311_04031.elimRamseyLIRA_sat_iff_real`: semantic equivalence over `ℝ`
  (**Theorem `thm:mixed-main`**).
* `Papers.arxiv_2311_04031.elimRamseyLIRA_sat_iff_rat`: semantic equivalence over `ℚ`
  (**Theorem `thm:mixed-rational-main`**).

Linear size bounds live in `Ramsey/MixedUnitCoeffs.lean`; polynomial-time computability and
**Corollary `lira-infinite-clique-np`** live in `Ramsey/MixedMainPolyTime.lean`.
-/

public section

namespace Papers.arxiv_2311_04031

private def mixedSigmaProp (inp : RamseyLIRAInput)
    (col : Fin (mixedDecompNNF inp).atoms.length → Bool) : Prop :=
  ((mixedDecompNNF inp).mapAtomsIdx fun k _ => k).eval
    (fun k => if hk : k < (mixedDecompNNF inp).atoms.length then col ⟨k, hk⟩ = true else False)

private def mixedLIARel (inp : RamseyLIRAInput) (zI : Fin inp.freeSorts.length → ℤ)
    (col : Fin (mixedDecompNNF inp).atoms.length → Bool)
    (xI yI : Fin inp.dimSorts.length → ℤ) : Prop :=
  ∃ wI : Fin (decomposeLIRA (mixedOrigEx inp)).numBoundInt → ℤ,
    (mixedLIAInput inp).body.eval (LinAtom.eval
      (extend4 xI yI (Fin.append zI (fun k => if col k then 1 else 0)) wI))

private def mixedLRARel (K : Type) [Field K] [LinearOrder K]
    (inp : RamseyLIRAInput) (zR : Fin inp.freeSorts.length → K)
    (col : Fin (mixedDecompNNF inp).atoms.length → Bool)
    (xR yR : Fin inp.dimSorts.length → K) : Prop :=
  ∃ wR : Fin (decomposeLIRA (mixedOrigEx inp)).numBoundReal → K,
    (mixedLRAInput inp).body.eval (LinAtom.eval
      (extend4 xR yR (Fin.append zR (fun k => if col k then 1 else 0)) wR))

private abbrev mixedDec (inp : RamseyLIRAInput) : ExDecompFormula :=
  decomposeLIRA (mixedOrigEx inp)

private abbrev mixedNNF (inp : RamseyLIRAInput) : BoolFormula (Bool × DecompAtom) :=
  (mixedDec inp).body.toNNF true

private abbrev mixedLiaRam (inp : RamseyLIRAInput) : ExLinFormula :=
  elimRamseyLIA (mixedLIAInput inp)

private abbrev mixedLraRam (inp : RamseyLIRAInput) : ExLinFormula :=
  elimRamseyLRA (mixedLRAInput inp)

private theorem mixed_step1 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K]
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → K) :
    inp.Holds K z ↔
      RespectsSorts inp.freeSorts z ∧
      HasInfiniteClique (fun p q : (Fin inp.dimSorts.length → ℤ) × (Fin inp.dimSorts.length → K) =>
        ∃ (wI : Fin (decomposeLIRA (mixedOrigEx inp)).numBoundInt → ℤ)
          (wR : Fin (decomposeLIRA (mixedOrigEx inp)).numBoundReal → K),
          (decomposeLIRA (mixedOrigEx inp)).body.eval
            (DecompAtom.eval (extend4 p.1 q.1 (fun i => ⌊z i⌋) wI)
              (extend4 p.2 q.2 (fun i => z i - (⌊z i⌋ : K)) wR))) := by
  let dec := mixedDec inp
  let d := inp.dimSorts.length
  let m := inp.freeSorts.length
  let bI := dec.numBoundInt
  let bR := dec.numBoundReal
  let zI : Fin m → ℤ := fun i => ⌊z i⌋
  let zR : Fin m → K := fun i => z i - (⌊z i⌋ : K)
  have hzR_frac : ∀ i : Fin m, 0 ≤ zR i ∧ zR i < 1 := fun i =>
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hz_sum : ∀ i : Fin m, (zI i : K) + zR i = z i := fun i => add_sub_cancel (⌊z i⌋ : K) (z i)
  change inp.Holds K z ↔
      RespectsSorts inp.freeSorts z ∧
      HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin d → K) =>
        ∃ (wI : Fin bI → ℤ) (wR : Fin bR → K),
          dec.body.eval (DecompAtom.eval (extend4 p.1 q.1 zI wI) (extend4 p.2 q.2 zR wR)))
  have hfree_len : (mixedOrigEx inp).freeSorts.length = d + d + m := by
    simp [d, m, List.length_append, add_assoc]
  have hdec_spec : ∀ (xI yI : Fin d → ℤ) (xR yR : Fin d → K),
      (∃ (wI : Fin bI → ℤ) (wR : Fin bR → K),
        dec.body.eval (DecompAtom.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR))) ↔
      (∀ l : Fin d, 0 ≤ xR l ∧ xR l < 1) ∧ (∀ l : Fin d, 0 ≤ yR l ∧ yR l < 1) ∧
      RespectsSorts inp.dimSorts (fun l => (xI l : K) + xR l) ∧
      RespectsSorts inp.dimSorts (fun l => (yI l : K) + yR l) ∧
      RespectsSorts inp.freeSorts z ∧
      ∃ w : Fin inp.boundSorts.length → K,
        RespectsSorts inp.boundSorts w ∧
        inp.body.eval (LIRAAtom.eval
          (extend4 (fun l => (xI l : K) + xR l) (fun l => (yI l : K) + yR l) z w)) := by
    intro xI yI xR yR
    let pI : Fin (mixedOrigEx inp).freeSorts.length → ℤ :=
      fun i => mixedPack3 xI yI zI ⟨i.val, hfree_len ▸ i.isLt⟩
    let pR : Fin (mixedOrigEx inp).freeSorts.length → K :=
      fun i => mixedPack3 xR yR zR ⟨i.val, hfree_len ▸ i.isLt⟩
    have hspec := decomposeLIRA_spec (R := K) (mixedOrigEx inp) pI pR
    have hsat_eq : dec.Sat K pI pR ↔
        ∃ (wI : Fin bI → ℤ) (wR : Fin bR → K),
          dec.body.eval (DecompAtom.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR)) := by
      have hext_cast : ∀ {α : Type} [Zero α] {m₁ m₂ n : ℕ} (hm : m₁ = m₂)
          (f : Fin m₁ → α) (g : Fin m₂ → α) (w : Fin n → α),
          (∀ i : Fin m₁, f i = g ⟨i.val, hm ▸ i.isLt⟩) → extend2 f w = extend2 g w := by
        intro α _ m₁ m₂ n hm f g w hfg
        subst hm; congr 1; funext i; exact hfg i
      have hsat : dec.Sat K pI pR ↔
          ∃ (wI : Fin bI → ℤ) (wR : Fin bR → K),
            dec.body.eval (DecompAtom.eval
              (extend2 (m := dec.numFree) pI wI) (extend2 (m := dec.numFree) pR wR)) :=
        ExDecompFormula.sat_iff K dec pI pR
      rw [hsat]
      refine exists_congr fun wI => exists_congr fun wR => ?_
      have hdec_free : dec.numFree = d + d + m := hfree_len
      have hI : extend2 (m := dec.numFree) pI wI = extend4 xI yI zI wI := by
        rw [← extend2_mixedPack3_eq_extend4]
        exact hext_cast (m₁ := dec.numFree) hdec_free pI (mixedPack3 xI yI zI) wI (fun _ => rfl)
      have hR : extend2 (m := dec.numFree) pR wR = extend4 xR yR zR wR := by
        rw [← extend2_mixedPack3_eq_extend4]
        exact hext_cast (m₁ := dec.numFree) hdec_free pR (mixedPack3 xR yR zR) wR (fun _ => rfl)
      rw [hI, hR]
    rw [← hsat_eq, hspec]
    have hpack_sum : (fun i : Fin (mixedOrigEx inp).freeSorts.length => (pI i : K) + pR i) =
        fun i => mixedPack3 (fun l => (xI l : K) + xR l) (fun l => (yI l : K) + yR l) z
          ⟨i.val, hfree_len ▸ i.isLt⟩ := by
      funext i
      dsimp only [pI, pR]
      let j : Fin (d + d + m) := ⟨i.val, hfree_len ▸ i.isLt⟩
      change ((mixedPack3 xI yI zI j : ℤ) : K) + mixedPack3 xR yR zR j = _
      by_cases h1 : j.val < d
      · rw [mixedPack3_x _ _ _ j h1, mixedPack3_x _ _ _ j h1, mixedPack3_x _ _ _ j h1]
      · by_cases h2 : j.val < 2 * d
        · rw [mixedPack3_y _ _ _ j (by omega) h2, mixedPack3_y _ _ _ j (by omega) h2,
            mixedPack3_y _ _ _ j (by omega) h2]
        · rw [mixedPack3_z _ _ _ j (by omega), mixedPack3_z _ _ _ j (by omega),
            mixedPack3_z _ _ _ j (by omega), hz_sum]
    have hfr_iff : (∀ i : Fin (mixedOrigEx inp).freeSorts.length, 0 ≤ pR i ∧ pR i < 1) ↔
        (∀ l : Fin d, 0 ≤ xR l ∧ xR l < 1) ∧ (∀ l : Fin d, 0 ≤ yR l ∧ yR l < 1) := by
      constructor
      · intro h
        refine ⟨fun l => ?_, fun l => ?_⟩
        · have h1 := h ⟨l.val, by rw [hfree_len]; omega⟩
          simpa [pR, l.isLt] using h1
        · have h1 := h ⟨d + l.val, by rw [hfree_len]; omega⟩
          have hge : d ≤ (⟨d + l.val, by omega⟩ : Fin (d + d + m)).val := by dsimp; omega
          have hlt : (⟨d + l.val, by omega⟩ : Fin (d + d + m)).val < 2 * d := by dsimp; omega
          dsimp only [pR] at h1
          rw [mixedPack3_y _ _ _ ⟨d + l.val, by omega⟩ hge hlt] at h1
          simpa [show d + l.val - d = l.val by omega] using h1
      · rintro ⟨hx, hy⟩ i
        dsimp only [pR]
        let j : Fin (d + d + m) := ⟨i.val, hfree_len ▸ i.isLt⟩
        change 0 ≤ mixedPack3 xR yR zR j ∧ mixedPack3 xR yR zR j < 1
        by_cases h1 : j.val < d
        · simp [h1, hx]
        · by_cases h2 : j.val < 2 * d
          · rw [mixedPack3_y _ _ _ j (by omega) h2]; exact hy _
          · rw [mixedPack3_z _ _ _ j (by omega)]; exact hzR_frac _
    have hsort_iff :
        RespectsSorts (mixedOrigEx inp).freeSorts (fun i => (pI i : K) + pR i) ↔
        RespectsSorts inp.dimSorts (fun l => (xI l : K) + xR l) ∧
        RespectsSorts inp.dimSorts (fun l => (yI l : K) + yR l) ∧
        RespectsSorts inp.freeSorts z := by
      rw [hpack_sum]
      constructor
      · intro h
        refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
        · have h1 := h ⟨l.val, by rw [hfree_len]; omega⟩ (by
            simp only [mixedOrigEx_freeSorts]
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
                List.getElem_append_left l.isLt]; exact hl)
          dsimp only at h1
          have hl' : (⟨l.val, by omega⟩ : Fin (d + d + m)).val < d := l.isLt
          simpa only [mixedPack3_x _ _ _ ⟨l.val, by omega⟩ hl'] using h1
        · have h1 := h ⟨d + l.val, by rw [hfree_len]; omega⟩ (by
            simp only [mixedOrigEx_freeSorts]
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
                List.getElem_append_right (by omega : d ≤ d + l.val)]
            have heq : d + l.val - inp.dimSorts.length = l.val := by dsimp [d]; omega
            simp only [heq]; exact hl)
          dsimp only at h1
          have hge : d ≤ (⟨d + l.val, by omega⟩ : Fin (d + d + m)).val := by dsimp; omega
          have hlt : (⟨d + l.val, by omega⟩ : Fin (d + d + m)).val < 2 * d := by dsimp; omega
          rw [mixedPack3_y _ _ _ ⟨d + l.val, by omega⟩ hge hlt] at h1
          have heq : d + l.val - d = l.val := by omega
          simpa only [heq] using h1
        · have h1 := h ⟨2 * d + l.val, by rw [hfree_len]; omega⟩ (by
            simp only [mixedOrigEx_freeSorts]
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            have heq : 2 * d + l.val - (inp.dimSorts ++ inp.dimSorts).length = l.val := by
              rw [List.length_append]; dsimp [d]; omega
            simp only [heq]; exact hl)
          dsimp only at h1
          have hge : 2 * d ≤ (⟨2 * d + l.val, by omega⟩ : Fin (d + d + m)).val := by dsimp; omega
          rw [mixedPack3_z _ _ _ ⟨2 * d + l.val, by omega⟩ hge] at h1
          have heq : 2 * d + l.val - 2 * d = l.val := by omega
          simpa only [heq] using h1
      · rintro ⟨hx, hy, hz'⟩ i hi
        dsimp only
        let j : Fin (d + d + m) := ⟨i.val, hfree_len ▸ i.isLt⟩
        by_cases h1 : i.val < d
        · rw [mixedPack3_x _ _ _ j h1]
          apply hx ⟨i.val, h1⟩
          simp only [mixedOrigEx_freeSorts] at hi
          have h1' : i.val < (inp.dimSorts ++ inp.dimSorts).length := by
            rw [List.length_append]; dsimp [d] at h1; omega
          rw [List.getElem_append_left h1', List.getElem_append_left h1] at hi
          exact hi
        · by_cases h2 : i.val < 2 * d
          · rw [mixedPack3_y _ _ _ j (by dsimp [j]; omega) (by dsimp [j]; omega)]
            apply hy ⟨i.val - d, by omega⟩
            simp only [mixedOrigEx_freeSorts] at hi
            have h2' : i.val < (inp.dimSorts ++ inp.dimSorts).length := by
              rw [List.length_append]; dsimp [d] at h2; omega
            have hge : inp.dimSorts.length ≤ i.val := by dsimp [d] at h1; omega
            rw [List.getElem_append_left h2', List.getElem_append_right hge] at hi
            exact hi
          · rw [mixedPack3_z _ _ _ j (by dsimp [j]; omega)]
            apply hz' ⟨i.val - 2 * d, by omega⟩
            simp only [mixedOrigEx_freeSorts] at hi
            have h2' : (inp.dimSorts ++ inp.dimSorts).length ≤ i.val := by
              rw [List.length_append]; dsimp [d] at h2; omega
            rw [List.getElem_append_right h2'] at hi
            have heq : i.val - (inp.dimSorts ++ inp.dimSorts).length = i.val - 2 * d := by
              rw [List.length_append]; dsimp [d]; omega
            simp only [heq] at hi
            exact hi
    have hbody_eq : ∀ w : Fin (mixedOrigEx inp).boundSorts.length → K,
        extend2 (fun i => (pI i : K) + pR i) w =
        extend4 (fun l => (xI l : K) + xR l) (fun l => (yI l : K) + yR l) z w := by
      intro w
      rw [hpack_sum, ← extend2_mixedPack3_eq_extend4]
      have hext_cast : ∀ {m₁ m₂ n : ℕ} (hm : m₁ = m₂)
          (f : Fin m₁ → K) (g : Fin m₂ → K) (w' : Fin n → K),
          (∀ i : Fin m₁, f i = g ⟨i.val, hm ▸ i.isLt⟩) → extend2 f w' = extend2 g w' := by
        intro m₁ m₂ n hm f g w' hfg
        subst hm; congr 1; funext i; exact hfg i
      exact hext_cast hfree_len _ _ w (fun _ => rfl)
    have hEx : ExLIRAFormula.Sat K (mixedOrigEx inp) (fun i => (pI i : K) + pR i) ↔
        RespectsSorts inp.dimSorts (fun l => (xI l : K) + xR l) ∧
        RespectsSorts inp.dimSorts (fun l => (yI l : K) + yR l) ∧
        RespectsSorts inp.freeSorts z ∧
        ∃ w : Fin inp.boundSorts.length → K,
          RespectsSorts inp.boundSorts w ∧
          inp.body.eval (LIRAAtom.eval
            (extend4 (fun l => (xI l : K) + xR l) (fun l => (yI l : K) + yR l) z w)) := by
      simp only [ExLIRAFormula.sat_iff]
      rw [hsort_iff]
      refine ⟨fun ⟨⟨hx, hy, hz'⟩, w, hw, hb⟩ => ⟨hx, hy, hz', w, hw, hbody_eq w ▸ hb⟩,
        fun ⟨hx, hy, hz', w, hw, hb⟩ => ⟨⟨hx, hy, hz'⟩, w, hw, (hbody_eq w).symm ▸ hb⟩⟩
    rw [hfr_iff, hEx]
    tauto
  constructor
  · rintro ⟨hzS, seq, hseq_inj, hseq_edge⟩
    refine ⟨hzS, fun i => (fun l => ⌊(seq i).1 l⌋, fun l => (seq i).1 l - (⌊(seq i).1 l⌋ : K)),
      ?_, fun i j hij => ?_⟩
    · intro i j heq
      apply hseq_inj; apply Subtype.ext; funext l
      have h1 := congrFun (congrArg Prod.fst heq) l
      have h2 := congrFun (congrArg Prod.snd heq) l
      dsimp only at h1 h2
      have hsum1 : ((⌊(seq i).1 l⌋ : ℤ) : K) +
          ((seq i).1 l - (⌊(seq i).1 l⌋ : K)) = (seq i).1 l := by ring
      have hsum2 : ((⌊(seq j).1 l⌋ : ℤ) : K) +
          ((seq j).1 l - (⌊(seq j).1 l⌋ : K)) = (seq j).1 l := by ring
      rw [← hsum1, ← hsum2, h2, h1]
    · dsimp only
      rw [hdec_spec]
      have hfr : ∀ k l, 0 ≤ (seq k).1 l - (⌊(seq k).1 l⌋ : K) ∧
          (seq k).1 l - (⌊(seq k).1 l⌋ : K) < 1 := fun k l =>
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      have hrec : ∀ k, (fun l => (⌊(seq k).1 l⌋ : K) + ((seq k).1 l - (⌊(seq k).1 l⌋ : K))) =
          (seq k).1 := fun k => by funext l; ring
      rw [hrec i, hrec j]
      exact ⟨hfr i, hfr j, (seq i).2, (seq j).2, hzS, hseq_edge hij⟩
  · rintro ⟨hzS, seq, hseq_inj, hseq_edge⟩
    have hprop : ∀ k : ℕ, (∀ l : Fin d, 0 ≤ (seq k).2 l ∧ (seq k).2 l < 1) ∧
        RespectsSorts inp.dimSorts (fun l => ((seq k).1 l : K) + (seq k).2 l) := fun k => by
      have h := (hdec_spec (seq k).1 (seq (k + 1)).1 (seq k).2 (seq (k + 1)).2).mp
        (hseq_edge (Nat.lt_succ_self k))
      exact ⟨h.1, h.2.2.1⟩
    refine ⟨hzS, fun k => ⟨fun l => ((seq k).1 l : K) + (seq k).2 l, (hprop k).2⟩, ?_,
      fun i j hij => ?_⟩
    · intro i j heq
      apply hseq_inj
      have hval := congrArg Subtype.val heq
      apply Prod.ext <;> funext l
      · exact (intCast_add_frac_inj ((hprop i).1 l) ((hprop j).1 l) (congrFun hval l)).1
      · exact (intCast_add_frac_inj ((hprop i).1 l) ((hprop j).1 l) (congrFun hval l)).2
    · exact ((hdec_spec _ _ _ _).mp (hseq_edge hij)).2.2.2.2.2

private theorem mixed_step2 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K]
    (hLRA : ∀ (r : RamseyLinInput) (zK : Fin r.numFree → K),
      (elimRamseyLRA r).Sat K zK ↔ r.Holds K zK)
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → K) :
    inp.Holds K z ↔
      RespectsSorts inp.freeSorts z ∧
      ∃ (col : Fin (mixedDecompNNF inp).atoms.length → Bool) (rBit : Bool),
        mixedSigmaProp inp col ∧
        ((elimRamseyLIA (mixedLIAInput inp)).Sat ℤ
            (Fin.append (fun i => ⌊z i⌋) (fun k => if col k then 1 else 0)) ∨
          (rBit = true ∧ ∃ xI : Fin inp.dimSorts.length → ℤ,
            mixedLIARel inp (fun i => ⌊z i⌋) col xI xI)) ∧
        ((elimRamseyLRA (mixedLRAInput inp)).Sat K
            (Fin.append (fun i => z i - (⌊z i⌋ : K)) (fun k => if col k then 1 else 0)) ∨
          (rBit = false ∧ ∃ xR : Fin inp.dimSorts.length → K,
            mixedLRARel K inp (fun i => z i - (⌊z i⌋ : K)) col xR xR)) := by
  classical
  let m := inp.freeSorts.length; let d := inp.dimSorts.length
  let zI : Fin m → ℤ := fun i => ⌊z i⌋; let zR : Fin m → K := fun i => z i - (⌊z i⌋ : K)
  let dec := mixedDec inp; let bI := dec.numBoundInt; let bR := dec.numBoundReal
  let nnf := mixedNNF inp; let atoms := nnf.atoms; let N := atoms.length
  let liaInp := mixedLIAInput inp; let lraInp := mixedLRAInput inp
  let liaRam := mixedLiaRam inp; let lraRam := mixedLraRam inp
  let liaRel := mixedLIARel inp zI
  let lraRel := mixedLRARel K inp zR
  let sigmaProp := mixedSigmaProp inp
  have hstep1 := mixed_step1 inp z
  have hliaRel_iff : ∀ (col : Fin N → Bool) (xI yI : Fin d → ℤ) (wI : Fin bI → ℤ),
      liaInp.body.eval (LinAtom.eval
        (extend4 xI yI (Fin.append zI (fun k => if col k then 1 else 0)) wI)) ↔
      ∀ k : Fin N, col k = true →
        match (atoms[k.val]'k.isLt).2 with
        | .lia a => if (atoms[k.val]'k.isLt).1 then a.eval (extend4 xI yI zI wI)
            else ¬a.eval (extend4 xI yI zI wI)
        | .lra _ => True := by
    intro col xI yI wI
    let valI := extend4 xI yI (Fin.append zI (fun k => if col k then 1 else 0)) wI
    have hq_val : ∀ k : Fin N, valI (2 * d + m + k.val) = if col k then 1 else 0 := fun k => by
      have heq : 2 * d + m + k.val = 2 * d + (m + k.val) := by omega
      rw [heq]
      have hlt : m + k.val < m + N := by omega
      dsimp only [valI]
      rw [extend4_z _ _ _ _ hlt]
      have hn : ¬(m + k.val < m) := by omega
      simp [Fin.append, Fin.addCases, hn]
    have hsh : (fun i => if i < 2 * inp.dimSorts.length + inp.freeSorts.length then valI i
        else valI (i +
          (BoolFormula.toNNF true (decomposeLIRA (mixedOrigEx inp)).body).atoms.length)) =
        extend4 xI yI zI wI :=
      shift_extend4_eq (R := ℤ) xI yI zI (fun k => if col k then 1 else 0) wI
    simp only [liaInp,       mixedLIAInput_body, BoolFormula.eval_conjList, List.mem_map]
    constructor
    · intro h k hck
      have hmem : (atoms[k.val]'k.isLt, k.val) ∈ atoms.zipIdx := by
        have hget : atoms.zipIdx[k.val]'(by simp [N, k.isLt]) = (atoms[k.val]'k.isLt, k.val) := by
          simp
        rw [← hget]; exact List.getElem_mem _
      have hk := h _ ⟨(atoms[k.val]'k.isLt, k.val), hmem, rfl⟩
      cases ha : (atoms[k.val]'k.isLt).2 with
      | lra _ => trivial
      | lia a =>
        rw [← Prod.mk.eta (p := atoms[k.val]'k.isLt), ha] at hk
        simp only [mkMixedSplitAtom_true_lia, BoolFormula.eval_imp, BoolFormula.eval_atom,
          LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
          LinExpr.eval_ofConst, sub_eq_zero, Int.cast_id] at hk
        have hq1 : valI (2 * d + m + k.val) = 1 := by rw [hq_val k, hck]; rfl
        have hk' := hk hq1
        cases hp1 : (atoms[k.val]'k.isLt).1 <;>
          simp only [hp1, Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
            BoolFormula.eval_not, eval_shiftBoundAtom] at hk' ⊢
        · rw [hsh] at hk'; exact hk'
        · rw [hsh] at hk'; exact hk'
    · rintro h _ ⟨⟨p, k⟩, hmem, rfl⟩
      obtain ⟨hk_lt, hp_eq⟩ : ∃ hk_lt : k < N, atoms[k]'hk_lt = p := by
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hget⟩ := hmem
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact ⟨hj, rfl⟩
      rcases p with ⟨pol, da⟩
      cases da with
      | lra _ => simp
      | lia a =>
        simp only [mkMixedSplitAtom_true_lia, BoolFormula.eval_imp, BoolFormula.eval_atom,
          LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
          LinExpr.eval_ofConst, sub_eq_zero, Int.cast_id]
        intro hq1
        have hck : col ⟨k, hk_lt⟩ = true := by
          have hqv := hq_val ⟨k, hk_lt⟩
          dsimp only [valI, d, m] at hqv
          cases hc : col ⟨k, hk_lt⟩
          · rw [hc] at hqv
            simp only [Bool.false_eq_true, ↓reduceIte] at hqv
            rw [hqv] at hq1
            exact absurd hq1 (by decide)
          · rfl
        have hk := h ⟨k, hk_lt⟩ hck
        rw [hp_eq] at hk
        cases pol <;>
          simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
            BoolFormula.eval_not, eval_shiftBoundAtom] at hk ⊢
        · rw [hsh]; exact hk
        · rw [hsh]; exact hk
  have hlraRel_iff : ∀ (col : Fin N → Bool) (xR yR : Fin d → K) (wR : Fin bR → K),
      lraInp.body.eval (LinAtom.eval
        (extend4 xR yR (Fin.append zR (fun k => if col k then 1 else 0)) wR)) ↔
      ∀ k : Fin N, col k = true →
        match (atoms[k.val]'k.isLt).2 with
        | .lia _ => True
        | .lra a => if (atoms[k.val]'k.isLt).1 then a.eval (extend4 xR yR zR wR)
            else ¬a.eval (extend4 xR yR zR wR) := by
    intro col xR yR wR
    let valR := extend4 xR yR (Fin.append zR (fun k => if col k then 1 else 0)) wR
    have hq_val : ∀ k : Fin N, valR (2 * d + m + k.val) = if col k then 1 else 0 := fun k => by
      have heq : 2 * d + m + k.val = 2 * d + (m + k.val) := by omega
      rw [heq]
      have hlt : m + k.val < m + N := by omega
      dsimp only [valR]
      rw [extend4_z _ _ _ _ hlt]
      have hn : ¬(m + k.val < m) := by omega
      simp [Fin.append, Fin.addCases, hn]
    have hsh : (fun i => if i < 2 * inp.dimSorts.length + inp.freeSorts.length then valR i
        else valR (i +
          (BoolFormula.toNNF true (decomposeLIRA (mixedOrigEx inp)).body).atoms.length)) =
        extend4 xR yR zR wR :=
      shift_extend4_eq (R := K) xR yR zR (fun k => if col k then 1 else 0) wR
    simp only [lraInp, mixedLRAInput_body, BoolFormula.eval_conjList, List.mem_map]
    constructor
    · intro h k hck
      have hmem : (atoms[k.val]'k.isLt, k.val) ∈ atoms.zipIdx := by
        have hget : atoms.zipIdx[k.val]'(by simp [N, k.isLt]) = (atoms[k.val]'k.isLt, k.val) := by
          simp
        rw [← hget]; exact List.getElem_mem _
      have hk := h _ ⟨(atoms[k.val]'k.isLt, k.val), hmem, rfl⟩
      cases ha : (atoms[k.val]'k.isLt).2 with
      | lia _ => trivial
      | lra a =>
        rw [← Prod.mk.eta (p := atoms[k.val]'k.isLt), ha] at hk
        simp only [mkMixedSplitAtom_false_lra, BoolFormula.eval_imp, BoolFormula.eval_atom,
          LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
          LinExpr.eval_ofConst, sub_eq_zero, Int.cast_one] at hk
        have hq1 : valR (2 * d + m + k.val) = 1 := by rw [hq_val k, hck]; rfl
        have hk' := hk hq1
        cases hp1 : (atoms[k.val]'k.isLt).1 <;>
          simp only [hp1, Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
            BoolFormula.eval_not, eval_shiftBoundAtom] at hk' ⊢
        · rw [hsh] at hk'; exact hk'
        · rw [hsh] at hk'; exact hk'
    · rintro h _ ⟨⟨p, k⟩, hmem, rfl⟩
      obtain ⟨hk_lt, hp_eq⟩ : ∃ hk_lt : k < N, atoms[k]'hk_lt = p := by
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hget⟩ := hmem
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact ⟨hj, rfl⟩
      rcases p with ⟨pol, da⟩
      cases da with
      | lia _ => simp
      | lra a =>
        simp only [mkMixedSplitAtom_false_lra, BoolFormula.eval_imp, BoolFormula.eval_atom,
          LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
          LinExpr.eval_ofConst, sub_eq_zero, Int.cast_one]
        intro hq1
        have hck : col ⟨k, hk_lt⟩ = true := by
          have hqv := hq_val ⟨k, hk_lt⟩
          dsimp only [valR, d, m] at hqv
          cases hc : col ⟨k, hk_lt⟩
          · rw [hc] at hqv
            simp only [Bool.false_eq_true, ↓reduceIte] at hqv
            rw [hqv] at hq1
            exact absurd hq1 zero_ne_one
          · rfl
        have hk := h ⟨k, hk_lt⟩ hck
        rw [hp_eq] at hk
        cases pol <;>
          simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
            BoolFormula.eval_not, eval_shiftBoundAtom] at hk ⊢
        · rw [hsh]; exact hk
        · rw [hsh]; exact hk
  have hdec_iff_col : ∀ (xI yI : Fin d → ℤ) (xR yR : Fin d → K),
      (∃ (wI : Fin bI → ℤ) (wR : Fin bR → K),
        dec.body.eval (DecompAtom.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR))) ↔
      ∃ col : Fin N → Bool, sigmaProp col ∧ liaRel col xI yI ∧ lraRel col xR yR := by
    intro xI yI xR yR
    constructor
    · rintro ⟨wI, wR, hbody⟩
      have hnnf : nnf.eval (fun p =>
          if p.1 then p.2.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR)
          else ¬p.2.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR)) := by
        simpa [nnf] using (BoolFormula.eval_toNNF _ true dec.body).mpr hbody
      let col : Fin N → Bool := fun k =>
        decide (if (atoms[k.val]'k.isLt).1 then
            (atoms[k.val]'k.isLt).2.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR)
          else ¬(atoms[k.val]'k.isLt).2.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR))
      refine ⟨col, ?_, ⟨wI, (hliaRel_iff col xI yI wI).mpr ?_⟩,
        ⟨wR, (hlraRel_iff col xR yR wR).mpr ?_⟩⟩
      · refine (BoolFormula.eval_mapAtomsIdx _ _ _ nnf ?_).mpr hnnf
        intro k hk
        have hkM : k < (mixedDecompNNF inp).atoms.length := hk
        simp only [hkM, ↓reduceDIte, col, decide_eq_true_eq]
        rfl
      · intro k hck
        have htr := of_decide_eq_true hck
        cases ha : (atoms[k.val]'k.isLt).2 with
        | lra _ => trivial
        | lia a => simpa [ha] using htr
      · intro k hck
        have htr := of_decide_eq_true hck
        cases ha : (atoms[k.val]'k.isLt).2 with
        | lia _ => trivial
        | lra a => simpa [ha] using htr
    · rintro ⟨col, hsig, ⟨wI, hwI⟩, ⟨wR, hwR⟩⟩
      have hI := (hliaRel_iff col xI yI wI).mp hwI
      have hR := (hlraRel_iff col xR yR wR).mp hwR
      refine ⟨wI, wR, ?_⟩
      have hnnf : nnf.eval (fun p =>
          if p.1 then p.2.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR)
          else ¬p.2.eval (extend4 xI yI zI wI) (extend4 xR yR zR wR)) := by
        refine (BoolFormula.isPositive_toNNF true dec.body).eval_of_mapAtomsIdx _ _ _ ?_ hsig
        intro k hk hck
        have hkM : k < (mixedDecompNNF inp).atoms.length := hk
        simp only [hkM, ↓reduceDIte] at hck
        cases ha : (nnf.atoms[k]'hk).2 with
        | lia a =>
          have ht := hI ⟨k, hk⟩ hck
          dsimp only [atoms] at ht
          rw [ha] at ht
          simpa [ha] using ht
        | lra a =>
          have ht := hR ⟨k, hk⟩ hck
          dsimp only [atoms] at ht
          rw [ha] at ht
          simpa [ha] using ht
      simpa [nnf] using (BoolFormula.eval_toNNF _ true dec.body).mp hnnf
  rw [hstep1]
  refine and_congr_right fun _ => ?_
  have hcl_eq : HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin d → K) =>
      ∃ (wI : Fin bI → ℤ) (wR : Fin bR → K),
        dec.body.eval (DecompAtom.eval (extend4 p.1 q.1 zI wI) (extend4 p.2 q.2 zR wR))) ↔
      HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin d → K) =>
        ∃ col : Fin N → Bool, sigmaProp col ∧ liaRel col p.1 q.1 ∧ lraRel col p.2 q.2) := by
    simp only [hasInfiniteClique_iff, hdec_iff_col]
  rw [hcl_eq, hasInfiniteClique_exists_iff]
  constructor
  · rintro ⟨col, hcl⟩
    have hsig : sigmaProp col := by
      obtain ⟨seq, _, hedge⟩ := hcl
      exact (hedge (show 0 < 1 by omega)).1
    have hprod : HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin d → K) =>
        liaRel col p.1 q.1 ∧ lraRel col p.2 q.2) := by
      obtain ⟨seq, hinj, hedge⟩ := hcl
      exact ⟨seq, hinj, fun _ _ hij => (hedge hij).2⟩
    rw [hasInfiniteClique_prod_iff] at hprod
    rcases hprod with ⟨hclI, hclR⟩ | ⟨hclI, xR, hxR⟩ | ⟨⟨xI, hxI⟩, hclR⟩
    · refine ⟨col, false, hsig, Or.inl ((elimRamseyLIA_sat_iff liaInp _).mpr hclI),
        Or.inl ((hLRA lraInp _).mpr hclR)⟩
    · refine ⟨col, false, hsig, Or.inl ((elimRamseyLIA_sat_iff liaInp _).mpr hclI),
        Or.inr ⟨rfl, xR, hxR⟩⟩
    · refine ⟨col, true, hsig, Or.inr ⟨rfl, xI, hxI⟩,
        Or.inl ((hLRA lraInp _).mpr hclR)⟩
  · rintro ⟨col, rBit, hsig, hI, hR⟩
    have hprod : HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin d → K) =>
        liaRel col p.1 q.1 ∧ lraRel col p.2 q.2) := by
      rw [hasInfiniteClique_prod_iff]
      rcases hI with hI | ⟨hr1, xI, hxI⟩
      · rcases hR with hR | ⟨hr0, xR, hxR⟩
        · exact Or.inl ⟨(elimRamseyLIA_sat_iff liaInp _).mp hI, (hLRA lraInp _).mp hR⟩
        · exact Or.inr (Or.inl ⟨(elimRamseyLIA_sat_iff liaInp _).mp hI, xR, hxR⟩)
      · rcases hR with hR | ⟨hr0, _⟩
        · exact Or.inr (Or.inr ⟨⟨xI, hxI⟩, (hLRA lraInp _).mp hR⟩)
        · rw [hr1] at hr0; cases hr0
    obtain ⟨seq, hinj, hedge⟩ := hprod
    exact ⟨col, seq, hinj, fun _ _ hij => ⟨hsig, hedge hij⟩⟩

private theorem comp_renMixedRam_eq_extend2 {α : Type*} [Zero α] {m N b : ℕ}
    (val : ℕ → α) (offZ offQ offW offZero : ℕ)
    (z : Fin m → α) (q : Fin N → α) (w : Fin b → α)
    (hz : ∀ i : Fin m, val (offZ + i.val) = z i)
    (hq : ∀ k : Fin N, val (offQ + k.val) = q k)
    (hw : ∀ j : Fin b, val (offW + j.val) = w j)
    (hzero : val offZero = 0) :
    (val ∘ renMixedRam m N b offZ offQ offW offZero) = extend2 (Fin.append z q) w := by
  funext idx
  simp only [Function.comp_def, renMixedRam_eq]
  by_cases h1 : idx < m
  · simp only [h1, ↓reduceIte]
    rw [extend2_left _ _ (by omega),
      show (⟨idx, by omega⟩ : Fin (m + N)) = Fin.castAdd N ⟨idx, h1⟩ from Fin.ext rfl,
      Fin.append_left]
    exact hz ⟨idx, h1⟩
  · by_cases h2 : idx < m + N
    · simp only [h1, h2, ↓reduceIte]
      rw [extend2_left _ _ h2,
        show (⟨idx, h2⟩ : Fin (m + N)) = Fin.natAdd m ⟨idx - m, by omega⟩ from
          Fin.ext (by dsimp; omega), Fin.append_right]
      exact hq ⟨idx - m, by omega⟩
    · by_cases h3 : idx < m + N + b
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [extend2_of_right _ _ (i := idx) (by omega) (by omega)]
        exact hw ⟨idx - (m + N), by omega⟩
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [extend2_ge _ _ (i := idx) (by omega)]
        exact hzero

private theorem comp_renMixedDiag_eq_extend4 {α : Type*} [Zero α] {d m N b : ℕ}
    (val : ℕ → α) (offX offZ offQ offW offZero : ℕ)
    (x : Fin d → α) (z : Fin m → α) (q : Fin N → α) (w : Fin b → α)
    (hx : ∀ i : Fin d, val (offX + i.val) = x i)
    (hz : ∀ i : Fin m, val (offZ + i.val) = z i)
    (hq : ∀ k : Fin N, val (offQ + k.val) = q k)
    (hw : ∀ j : Fin b, val (offW + j.val) = w j)
    (hzero : val offZero = 0) :
    (val ∘ renMixedDiag d m N b offX offZ offQ offW offZero) = extend4 x x (Fin.append z q) w := by
  funext idx
  simp only [Function.comp_def, renMixedDiag_eq]
  by_cases h1 : idx < d
  · simp only [h1, ↓reduceIte]
    rw [extend4_x _ _ _ _ h1]
    exact hx ⟨idx, h1⟩
  · by_cases h2 : idx < 2 * d
    · simp only [h1, h2, ↓reduceIte]
      rw [extend4_of_y _ _ _ _ (by omega) (by omega)]
      exact hx ⟨idx - d, by omega⟩
    · by_cases h3 : idx < 2 * d + m
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [extend4_of_z _ _ _ _ (by omega) (by omega),
          show (⟨idx - 2 * d, by omega⟩ : Fin (m + N)) = Fin.castAdd N ⟨idx - 2 * d, by omega⟩
            from Fin.ext rfl, Fin.append_left]
        exact hz ⟨idx - 2 * d, by omega⟩
      · by_cases h4 : idx < 2 * d + m + N
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          rw [extend4_of_z _ _ _ _ (by omega) (by omega),
            show (⟨idx - 2 * d, by omega⟩ : Fin (m + N)) =
              Fin.natAdd m ⟨idx - 2 * d - m, by omega⟩ from Fin.ext (by dsimp; omega),
            Fin.append_right, show idx - (2 * d + m) = idx - 2 * d - m by omega]
          exact hq ⟨idx - 2 * d - m, by omega⟩
        · by_cases h5 : idx < 2 * d + m + N + b
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            rw [extend4_of_w _ _ _ _ (by omega) (by omega),
              show idx - (2 * d + m + N) = idx - (2 * d + (m + N)) by omega]
            exact hw ⟨idx - (2 * d + (m + N)), by omega⟩
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            rw [extend4_ge _ _ _ _ (by omega)]
            exact hzero

private theorem comp_renMixedRam_eq_intCast_extend2 {K : Type*} [Ring K] {m N b : ℕ}
    (val : ℕ → K) (offZ offQ offW offZero : ℕ)
    (z : Fin m → ℤ) (q : Fin N → ℤ) (w : Fin b → ℤ)
    (hz : ∀ i : Fin m, val (offZ + i.val) = (z i : K))
    (hq : ∀ k : Fin N, val (offQ + k.val) = (q k : K))
    (hw : ∀ j : Fin b, val (offW + j.val) = (w j : K))
    (hzero : val offZero = 0) :
    (val ∘ renMixedRam m N b offZ offQ offW offZero) =
      fun idx => ((extend2 (Fin.append z q) w idx : ℤ) : K) := by
  have h := comp_renMixedRam_eq_extend2 val offZ offQ offW offZero
    (fun i => (z i : K)) (fun k => (q k : K)) (fun j => (w j : K)) hz hq hw hzero
  rw [h]; funext idx
  by_cases h1 : idx < m + N
  · rw [extend2_left _ _ h1, extend2_left _ _ h1]
    by_cases hm : idx < m
    · rw [show (⟨idx, h1⟩ : Fin (m + N)) = Fin.castAdd N ⟨idx, hm⟩ from Fin.ext rfl,
        Fin.append_left, Fin.append_left]
    · rw [show (⟨idx, h1⟩ : Fin (m + N)) = Fin.natAdd m ⟨idx - m, by omega⟩ from
        Fin.ext (by dsimp; omega), Fin.append_right, Fin.append_right]
  · by_cases h2 : idx < m + N + b
    · rw [extend2_of_right _ _ (i := idx) (by omega) (by omega),
        extend2_of_right _ _ (i := idx) (by omega) (by omega)]
    · rw [extend2_ge _ _ (i := idx) (by omega), extend2_ge _ _ (i := idx) (by omega),
        Int.cast_zero]

private theorem comp_renMixedDiag_eq_intCast_extend4 {K : Type*} [Ring K] {d m N b : ℕ}
    (val : ℕ → K) (offX offZ offQ offW offZero : ℕ)
    (x : Fin d → ℤ) (z : Fin m → ℤ) (q : Fin N → ℤ) (w : Fin b → ℤ)
    (hx : ∀ i : Fin d, val (offX + i.val) = (x i : K))
    (hz : ∀ i : Fin m, val (offZ + i.val) = (z i : K))
    (hq : ∀ k : Fin N, val (offQ + k.val) = (q k : K))
    (hw : ∀ j : Fin b, val (offW + j.val) = (w j : K))
    (hzero : val offZero = 0) :
    (val ∘ renMixedDiag d m N b offX offZ offQ offW offZero) =
      fun idx => ((extend4 x x (Fin.append z q) w idx : ℤ) : K) := by
  have h := comp_renMixedDiag_eq_extend4 val offX offZ offQ offW offZero
    (fun i => (x i : K)) (fun i => (z i : K)) (fun k => (q k : K)) (fun j => (w j : K))
    hx hz hq hw hzero
  rw [h]; funext idx
  by_cases h1 : idx < d
  · rw [extend4_x _ _ _ _ h1, extend4_x _ _ _ _ h1]
  · by_cases h2 : idx < 2 * d
    · rw [extend4_of_y _ _ _ _ (by omega) (by omega),
        extend4_of_y _ _ _ _ (by omega) (by omega)]
    · by_cases h3 : idx < 2 * d + (m + N)
      · rw [extend4_of_z _ _ _ _ (by omega) (by omega),
          extend4_of_z _ _ _ _ (by omega) (by omega)]
        by_cases hm : idx - 2 * d < m
        · rw [show (⟨idx - 2 * d, by omega⟩ : Fin (m + N)) = Fin.castAdd N ⟨idx - 2 * d, hm⟩
            from Fin.ext rfl, Fin.append_left, Fin.append_left]
        · rw [show (⟨idx - 2 * d, by omega⟩ : Fin (m + N)) =
            Fin.natAdd m ⟨idx - 2 * d - m, by omega⟩ from Fin.ext (by dsimp; omega),
            Fin.append_right, Fin.append_right]
      · by_cases h4 : idx < 2 * d + (m + N) + b
        · rw [extend4_of_w _ _ _ _ (by omega) (by omega),
            extend4_of_w _ _ _ _ (by omega) (by omega)]
        · rw [extend4_ge _ _ _ _ (by omega), extend4_ge _ _ _ _ (by omega), Int.cast_zero]

private theorem mixed_sat_fwd {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K]
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → K)
    (hsat : (elimRamseyLIRA inp).Sat K z) :
    RespectsSorts inp.freeSorts z ∧
    ∃ (col : Fin (mixedDecompNNF inp).atoms.length → Bool) (rBit : Bool),
      mixedSigmaProp inp col ∧
      ((elimRamseyLIA (mixedLIAInput inp)).Sat ℤ
          (Fin.append (fun i => ⌊z i⌋) (fun k => if col k then 1 else 0)) ∨
        (rBit = true ∧ ∃ xI : Fin inp.dimSorts.length → ℤ,
          mixedLIARel inp (fun i => ⌊z i⌋) col xI xI)) ∧
      ((elimRamseyLRA (mixedLRAInput inp)).Sat K
          (Fin.append (fun i => z i - (⌊z i⌋ : K)) (fun k => if col k then 1 else 0)) ∨
        (rBit = false ∧ ∃ xR : Fin inp.dimSorts.length → K,
          mixedLRARel K inp (fun i => z i - (⌊z i⌋ : K)) col xR xR)) := by
  classical
  let d := inp.dimSorts.length; let m := inp.freeSorts.length
  let offZI := m; let offZR := 2 * m; let offQ := 3 * m
  let dec := mixedDec inp; let nnf := mixedNNF inp
  let atoms := nnf.atoms; let N := atoms.length
  let offR := 3 * m + N; let offLiaRam := offR + 1
  let bI := dec.numBoundInt; let bR := dec.numBoundReal
  let liaInp := mixedLIAInput inp; let lraInp := mixedLRAInput inp
  let liaRam := mixedLiaRam inp; let lraRam := mixedLraRam inp
  let zI : Fin m → ℤ := fun i => ⌊z i⌋; let zR : Fin m → K := fun i => z i - (⌊z i⌋ : K)
  have huLiaRam := unitCoeffs_elimRamseyLIA (unitCoeffs_mixedLIAInput inp)
  have huLiaDiag := unitCoeffs_mixedLIAInput inp
  have huLraRam := unitCoeffs_elimRamseyLRA (unitCoeffs_mixedLRAInput inp)
  have huLraDiag := unitCoeffs_mixedLRAInput inp
  let offLiaDiagX := offLiaRam + liaRam.numBound
  let offLiaDiagW := offLiaDiagX + d
  let offLraRam := offLiaDiagW + bI
  let offLraDiagX := offLraRam + lraRam.numBound
  let offLraDiagW := offLraDiagX + d
  let offZero := offLraDiagW + bR
  have hlenB : (elimRamseyLIRA inp).boundSorts.length =
      m + m + N + 1 + liaRam.numBound + (d + bI) + lraRam.numBound + (d + bR) :=
    elimRamseyLIRA_boundSorts_length inp
  have hoffZero : offZero = m + (elimRamseyLIRA inp).boundSorts.length := by
    rw [hlenB]
    dsimp [offZero, offLraDiagW, offLraDiagX, offLraRam, offLiaDiagW, offLiaDiagX, offLiaRam, offR]
    omega
  rcases hsat with ⟨hzS, bound, hboundS, hbody⟩
  refine ⟨hzS, ?_⟩
  let val : ℕ → K := extend2 z bound
  have hval_z : ∀ i : Fin m, val i.val = z i := fun i => extend2_left z bound i.isLt
  have hval_b : ∀ (j : ℕ) (hj : j < (elimRamseyLIRA inp).boundSorts.length),
      val (m + j) = bound ⟨j, hj⟩ := fun j hj => extend2_right z bound hj
  have hval_zero : val offZero = 0 := by
    rw [hoffZero]; exact extend2_ge z bound (le_refl _)
  have hfloor_b : ∀ (j : ℕ) (hj : j < (elimRamseyLIRA inp).boundSorts.length),
      (elimRamseyLIRA inp).boundSorts[j]'hj = true →
      ((⌊val (m + j)⌋ : ℤ) : K) = val (m + j) := fun j hj htrue => by
    rw [hval_b j hj]; exact hboundS ⟨j, hj⟩ htrue
  have hsort_int : ∀ (j : ℕ) (hj : j < (elimRamseyLIRA inp).boundSorts.length),
      j < m ∨ (2 * m ≤ j ∧ j < 2 * m + N + 1 + liaRam.numBound + (d + bI)) →
      (elimRamseyLIRA inp).boundSorts[j]'hj = true := by
    intro j hj hrange
    exact (getElem_boundSorts_iff m m N liaRam.numBound (d + bI) lraRam.numBound (d + bR)
      j hj).mpr (by omega)
  simp only [elimRamseyLIRA_body,
    BoolFormula.eval_atom,       BoolFormula.eval_and, BoolFormula.eval_or] at hbody
  obtain ⟨hzLink, hqDom, hrDom, hsig, hintBr, hrealBr⟩ := hbody
  have hzI_eq : ∀ i : Fin m, val (offZI + i.val) = (zI i : K) := fun i => by
    rw [BoolFormula.eval_conjList] at hzLink
    have hi := hzLink _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_and,         LIRAAtom.eval_eq,
      LIRATerm.eval_var, LIRATerm.eval_add,
          LIRATerm.eval_floor] at hi
    have h1 : val (offZI + i.val) = (⌊val i.val⌋ : K) := hi.1
    rw [h1, hval_z i]
  have hzR_eq : ∀ i : Fin m, val (offZR + i.val) = zR i := fun i => by
    rw [BoolFormula.eval_conjList] at hzLink
    have hi := hzLink _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_and,         LIRAAtom.eval_eq,
      LIRATerm.eval_var, LIRATerm.eval_add,
          LIRATerm.eval_floor] at hi
    have h1 := hzI_eq i
    have h2 := hi.2
    change val (offZI + i.val) + val (offZR + i.val) = val i.val at h2
    rw [h1, hval_z i] at h2
    dsimp only [zR]; linarith
  let col : Fin N → Bool := fun k => decide (val (offQ + k.val) = 1)
  have hq_eq : ∀ k : Fin N, val (offQ + k.val) = if col k then 1 else 0 := fun k => by
    rw [BoolFormula.eval_conjList] at hqDom
    have hk := hqDom _ (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_or,         LIRAAtom.eval_eq,
      LIRATerm.eval_const, LIRATerm.eval_var,           Int.cast_zero, Int.cast_one] at hk
    dsimp only [col]
    rcases hk with h0 | h1
    · change val (offQ + k.val) = 0 at h0; simp [h0]
    · change val (offQ + k.val) = 1 at h1; simp [h1]
  let rBit : Bool := decide (val offR = 1)
  have hr_eq : val offR = if rBit then 1 else 0 := by
    simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
      Int.cast_zero,
        Int.cast_one] at hrDom
    dsimp only [rBit]
    rcases hrDom with h0 | h1
    · change val offR = 0 at h0; simp [h0]
    · change val offR = 1 at h1; simp [h1]
  refine ⟨col, rBit, ?_, ?_, ?_⟩
  · refine (eval_mapAtomsIdx_congr
        (fun k _ => LIRAAtom.eq (.var (offQ + k)) (.const 1)) (fun k _ => k)
        (LIRAAtom.eval val)
        (fun k => if hk : k < (mixedDecompNNF inp).atoms.length then col ⟨k, hk⟩ = true else False)
        nnf fun k hk => ?_).mp hsig
    have hkM : k < (mixedDecompNNF inp).atoms.length := hk
    simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
      Int.cast_one, hkM, ↓reduceDIte]
    change val (offQ + k) = 1 ↔ col ⟨k, hkM⟩ = true
    rw [hq_eq ⟨k, hkM⟩]
    cases col ⟨k, hkM⟩ <;> simp
  · rcases hintBr with hram | ⟨hr1, hdiag⟩
    · left
      have hram' := (eval_map_unitLinAtomToLIRA _ val huLiaRam).mp hram
      let wRamI : Fin liaRam.numBound → ℤ := fun j => ⌊val (offLiaRam + j.val)⌋
      refine ⟨wRamI, ?_⟩
      have hfun : (val ∘ renMixedRam m N liaRam.numBound offZI offQ offLiaRam offZero) =
          fun idx => ((extend2
            (Fin.append zI (fun k => if col k then 1 else 0)) wRamI idx : ℤ) : K) :=
        comp_renMixedRam_eq_intCast_extend2 val offZI offQ offLiaRam offZero zI
          (fun k => if col k then 1 else 0) wRamI hzI_eq
          (fun k => by rw [hq_eq k]; cases col k <;> simp)
          (fun j => by
            have hj : 2 * m + N + 1 + j.val < (elimRamseyLIRA inp).boundSorts.length := by
              rw [hlenB]; omega
            have hfl := hfloor_b _ hj (hsort_int _ hj (Or.inr ⟨by omega, by omega⟩))
            have heq : m + (2 * m + N + 1 + j.val) = offLiaRam + j.val := by
              dsimp [offLiaRam, offR]; omega
            rw [heq] at hfl; exact hfl.symm)
          hval_zero
      change liaRam.body.eval (LinAtom.eval (val ∘
        renMixedRam m N liaRam.numBound offZI offQ offLiaRam offZero)) at hram'
      rw [hfun] at hram'
      exact (eval_boolFormula_intCast liaRam.body _).mp hram'
    · right
      have hrBit : rBit = true := by
        simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
          Int.cast_one] at hr1
        change val offR = 1 at hr1
        rw [hr_eq] at hr1
        cases hrb : rBit
        · simp [hrb] at hr1
        · rfl
      have hdiag' := (eval_map_unitLinAtomToLIRA _ val huLiaDiag).mp hdiag
      let xI : Fin d → ℤ := fun j => ⌊val (offLiaDiagX + j.val)⌋
      let wI : Fin bI → ℤ := fun j => ⌊val (offLiaDiagW + j.val)⌋
      refine ⟨hrBit, xI, wI, ?_⟩
      have hfun : (val ∘ renMixedDiag d m N bI offLiaDiagX offZI offQ offLiaDiagW offZero) =
          fun idx => ((extend4 xI xI
            (Fin.append zI (fun k => if col k then 1 else 0)) wI idx : ℤ) : K) :=
        comp_renMixedDiag_eq_intCast_extend4 val offLiaDiagX offZI offQ offLiaDiagW offZero
          xI zI (fun k => if col k then 1 else 0) wI
          (fun j => by
            have hj : 2 * m + N + 1 + liaRam.numBound + j.val <
                (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
            have hfl := hfloor_b _ hj (hsort_int _ hj (Or.inr ⟨by omega, by omega⟩))
            have heq : m + (2 * m + N + 1 + liaRam.numBound + j.val) = offLiaDiagX + j.val := by
              dsimp [offLiaDiagX, offLiaRam, offR]; omega
            rw [heq] at hfl; exact hfl.symm)
          hzI_eq (fun k => by rw [hq_eq k]; cases col k <;> simp)
          (fun j => by
            have hj : 2 * m + N + 1 + liaRam.numBound + d + j.val <
                (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
            have hfl := hfloor_b _ hj (hsort_int _ hj (Or.inr ⟨by omega, by omega⟩))
            have heq : m + (2 * m + N + 1 + liaRam.numBound + d + j.val) =
                offLiaDiagW + j.val := by
              dsimp [offLiaDiagW, offLiaDiagX, offLiaRam, offR]; omega
            rw [heq] at hfl; exact hfl.symm)
          hval_zero
      change liaInp.body.eval (LinAtom.eval (val ∘
        renMixedDiag d m N bI offLiaDiagX offZI offQ offLiaDiagW offZero)) at hdiag'
      rw [hfun] at hdiag'
      exact (eval_boolFormula_intCast liaInp.body _).mp hdiag'
  · rcases hrealBr with hram | ⟨hr0, hdiag⟩
    · left
      have hram' := (eval_map_unitLinAtomToLIRA _ val huLraRam).mp hram
      let wRamR : Fin lraRam.numBound → K := fun j => val (offLraRam + j.val)
      refine ⟨wRamR, ?_⟩
      have hfun : (val ∘ renMixedRam m N lraRam.numBound offZR offQ offLraRam offZero) =
          extend2 (Fin.append zR (fun k => if col k then 1 else 0)) wRamR :=
        comp_renMixedRam_eq_extend2 val offZR offQ offLraRam offZero zR
          (fun k => if col k then 1 else 0) wRamR hzR_eq hq_eq (fun _ => rfl) hval_zero
      change lraRam.body.eval (LinAtom.eval (val ∘
        renMixedRam m N lraRam.numBound offZR offQ offLraRam offZero)) at hram'
      rwa [hfun] at hram'
    · right
      have hrBit : rBit = false := by
        simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
          Int.cast_zero] at hr0
        change val offR = 0 at hr0
        rw [hr_eq] at hr0
        cases hrb : rBit
        · rfl
        · simp [hrb] at hr0
      have hdiag' := (eval_map_unitLinAtomToLIRA _ val huLraDiag).mp hdiag
      let xR : Fin d → K := fun j => val (offLraDiagX + j.val)
      let wR : Fin bR → K := fun j => val (offLraDiagW + j.val)
      refine ⟨hrBit, xR, wR, ?_⟩
      have hfun : (val ∘ renMixedDiag d m N bR offLraDiagX offZR offQ offLraDiagW offZero) =
          extend4 xR xR (Fin.append zR (fun k => if col k then 1 else 0)) wR :=
        comp_renMixedDiag_eq_extend4 val offLraDiagX offZR offQ offLraDiagW offZero
          xR zR (fun k => if col k then 1 else 0) wR (fun _ => rfl) hzR_eq hq_eq (fun _ => rfl)
          hval_zero
      change lraInp.body.eval (LinAtom.eval (val ∘
        renMixedDiag d m N bR offLraDiagX offZR offQ offLraDiagW offZero)) at hdiag'
      rwa [hfun] at hdiag'

private theorem fin_append_of_lt {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    {i : ℕ} (hi : i < m) (hmn : i < m + n) :
    Fin.append a b ⟨i, hmn⟩ = a ⟨i, hi⟩ := by
  rw [show (⟨i, hmn⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, hi⟩ from Fin.ext rfl, Fin.append_left]

private theorem fin_append_of_ge {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    {i : ℕ} (hi : ¬i < m) (hmn : i < m + n) :
    Fin.append a b ⟨i, hmn⟩ = b ⟨i - m, by omega⟩ := by
  rw [show (⟨i, hmn⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, by omega⟩ from
    Fin.ext (by dsimp; omega), Fin.append_right]

private theorem mixed_sat_bwd {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K]
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → K)
    (h : RespectsSorts inp.freeSorts z ∧
      ∃ (col : Fin (mixedDecompNNF inp).atoms.length → Bool) (rBit : Bool),
        mixedSigmaProp inp col ∧
        ((elimRamseyLIA (mixedLIAInput inp)).Sat ℤ
            (Fin.append (fun i => ⌊z i⌋) (fun k => if col k then 1 else 0)) ∨
          (rBit = true ∧ ∃ xI : Fin inp.dimSorts.length → ℤ,
            mixedLIARel inp (fun i => ⌊z i⌋) col xI xI)) ∧
        ((elimRamseyLRA (mixedLRAInput inp)).Sat K
            (Fin.append (fun i => z i - (⌊z i⌋ : K)) (fun k => if col k then 1 else 0)) ∨
          (rBit = false ∧ ∃ xR : Fin inp.dimSorts.length → K,
            mixedLRARel K inp (fun i => z i - (⌊z i⌋ : K)) col xR xR))) :
    (elimRamseyLIRA inp).Sat K z := by
  classical
  let liaInp := mixedLIAInput inp; let lraInp := mixedLRAInput inp
  let dec := mixedDec inp; let nnf := mixedNNF inp
  let atoms := nnf.atoms; let N := atoms.length
  let m := inp.freeSorts.length; let d := inp.dimSorts.length
  let bR := dec.numBoundReal; let bI := dec.numBoundInt
  let liaRam := mixedLiaRam inp; let lraRam := mixedLraRam inp
  let zI : Fin m → ℤ := fun i => ⌊z i⌋; let zR : Fin m → K := fun i => z i - (⌊z i⌋ : K)
  have hz_sum : ∀ i : Fin m, (zI i : K) + zR i = z i := fun i => add_sub_cancel (⌊z i⌋ : K) (z i)
  let liaRel := mixedLIARel inp zI
  let lraRel := mixedLRARel K inp zR
  have huLiaRam := unitCoeffs_elimRamseyLIA (unitCoeffs_mixedLIAInput inp)
  have huLiaDiag := unitCoeffs_mixedLIAInput inp
  have huLraRam := unitCoeffs_elimRamseyLRA (unitCoeffs_mixedLRAInput inp)
  have huLraDiag := unitCoeffs_mixedLRAInput inp
  let offZI := m
  let offZR := 2 * m
  let offQ := 3 * m
  let offR := 3 * m + N
  let offLiaRam := offR + 1
  let offLiaDiagX := offLiaRam + liaRam.numBound
  let offLiaDiagW := offLiaDiagX + d
  let offLraRam := offLiaDiagW + bI
  let offLraDiagX := offLraRam + lraRam.numBound
  let offLraDiagW := offLraDiagX + d
  let offZero := offLraDiagW + bR
  have hlenB : (elimRamseyLIRA inp).boundSorts.length =
      m + m + N + 1 + liaRam.numBound + (d + bI) + lraRam.numBound + (d + bR) :=
    elimRamseyLIRA_boundSorts_length inp
  have hoffZero : offZero = m + (elimRamseyLIRA inp).boundSorts.length := by
    rw [hlenB]
    dsimp [offZero, offLraDiagW, offLraDiagX, offLraRam, offLiaDiagW, offLiaDiagX, offLiaRam, offR]
    omega
  rcases h with ⟨hzS, col, rBit, hsig, hI, hR⟩
  let wRamI : Fin liaRam.numBound → ℤ :=
    if h : liaRam.Sat ℤ (Fin.append zI (fun k => if col k then 1 else 0)) then
      Classical.choose h
    else 0
  let xwI : (Fin d → ℤ) × (Fin bI → ℤ) :=
    if h : ∃ xI : Fin d → ℤ, liaRel col xI xI then
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else (0, 0)
  let wRamR : Fin lraRam.numBound → K :=
    if h : lraRam.Sat K (Fin.append zR (fun k => if col k then 1 else 0)) then
      Classical.choose h
    else 0
  let xwR : (Fin d → K) × (Fin bR → K) :=
    if h : ∃ xR : Fin d → K, lraRel col xR xR then
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else (0, 0)
  let bound : Fin (elimRamseyLIRA inp).boundSorts.length → K := fun j =>
    if h1 : j.val < m then (zI ⟨j.val, h1⟩ : K)
    else if h2 : j.val < 2 * m then zR ⟨j.val - m, by omega⟩
    else if h3 : j.val < 2 * m + N then
      if col ⟨j.val - 2 * m, by change j.val - 2 * m < N; omega⟩ then 1 else 0
    else if h4 : j.val < 2 * m + N + 1 then if rBit then 1 else 0
    else if h5 : j.val < 2 * m + N + 1 + liaRam.numBound then
      (wRamI ⟨j.val - (2 * m + N + 1), by omega⟩ : K)
    else if h6 : j.val < 2 * m + N + 1 + liaRam.numBound + d then
      (xwI.1 ⟨j.val - (2 * m + N + 1 + liaRam.numBound), by omega⟩ : K)
    else if h7 : j.val < 2 * m + N + 1 + liaRam.numBound + d + bI then
      (xwI.2 ⟨j.val - (2 * m + N + 1 + liaRam.numBound + d), by omega⟩ : K)
    else if h8 : j.val < 2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound then
      wRamR ⟨j.val - (2 * m + N + 1 + liaRam.numBound + d + bI), by omega⟩
    else if h9 : j.val < 2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d then
      xwR.1 ⟨j.val - (2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound), by omega⟩
    else
      xwR.2 ⟨j.val - (2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d),
        by rw [hlenB] at j; omega⟩
  have hboundS : RespectsSorts (elimRamseyLIRA inp).boundSorts bound := by
    intro j hj
    have hrange := (getElem_boundSorts_iff m m N liaRam.numBound (d + bI) lraRam.numBound
      (d + bR) j.val j.isLt).mp hj
    dsimp only [bound]
    by_cases h1 : j.val < m
    · simp only [h1, ↓reduceDIte, Int.floor_intCast]
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬(j.val < 2 * m) := by omega
      simp only [h2, ↓reduceDIte]
      by_cases h3 : j.val < 2 * m + N
      · simp only [h3, ↓reduceDIte]
        cases col ⟨j.val - 2 * m, by change j.val - 2 * m < N; omega⟩ <;> simp
      · simp only [h3, ↓reduceDIte]
        by_cases h4 : j.val < 2 * m + N + 1
        · simp only [h4, ↓reduceDIte]; cases rBit <;> simp
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : j.val < 2 * m + N + 1 + liaRam.numBound
          · simp only [h5, ↓reduceDIte, Int.floor_intCast]
          · simp only [h5, ↓reduceDIte]
            by_cases h6 : j.val < 2 * m + N + 1 + liaRam.numBound + d
            · simp only [h6, ↓reduceDIte, Int.floor_intCast]
            · have h7 : j.val < 2 * m + N + 1 + liaRam.numBound + d + bI := by omega
              simp only [h6, h7, ↓reduceDIte, Int.floor_intCast]
  let val : ℕ → K := extend2 z bound
  have hval_z : ∀ i : Fin m, val i.val = z i := fun i => extend2_left z bound i.isLt
  have hval_zero : val offZero = 0 := by
    rw [hoffZero]; exact extend2_ge z bound (le_refl _)
  have hval_zI : ∀ i : Fin m, val (offZI + i.val) = (zI i : K) := fun i => by
    have hj : i.val < (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    dsimp only [val, offZI]
    rw [extend2_right z bound hj]
    simp only [bound, i.isLt, ↓reduceDIte]
  have hval_zR : ∀ i : Fin m, val (offZR + i.val) = zR i := fun i => by
    have hj : m + i.val < (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offZR + i.val = m + (m + i.val) := by dsimp [offZR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(m + i.val < m) := by omega
    have h2 : m + i.val < 2 * m := by omega
    simp only [bound, h1, h2, ↓reduceDIte]
    exact congrArg zR (Fin.ext (by dsimp; omega))
  have hval_q : ∀ k : Fin N, val (offQ + k.val) = if col k then 1 else 0 := fun k => by
    have hj : 2 * m + k.val < (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offQ + k.val = m + (2 * m + k.val) := by dsimp [offQ]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + k.val < m) := by omega
    have h2 : ¬(2 * m + k.val < 2 * m) := by omega
    have h3 : 2 * m + k.val < 2 * m + N := by omega
    simp only [bound, h1, h2, h3, ↓reduceDIte]
    have hfin : (⟨2 * m + k.val - 2 * m, by change 2 * m + k.val - 2 * m < N; omega⟩ :
        Fin (mixedDecompNNF inp).atoms.length) = k := by apply Fin.ext; dsimp; omega
    rw [hfin]
  have hval_r : val offR = if rBit then 1 else 0 := by
    have hj : 2 * m + N < (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offR = m + (2 * m + N) := by dsimp [offR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N < m) := by omega
    have h2 : ¬(2 * m + N < 2 * m) := by omega
    have h3 : ¬(2 * m + N < 2 * m + N) := by omega
    have h4 : 2 * m + N < 2 * m + N + 1 := by omega
    simp only [bound, h1, h2, h3, h4, ↓reduceDIte]
  have hval_liaRam : ∀ j : Fin liaRam.numBound, val (offLiaRam + j.val) = (wRamI j : K) := by
    intro j
    have hj : 2 * m + N + 1 + j.val < (elimRamseyLIRA inp).boundSorts.length := by
      rw [hlenB]; omega
    have heq : offLiaRam + j.val = m + (2 * m + N + 1 + j.val) := by
      dsimp [offLiaRam, offR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N + 1 + j.val < m) := by omega
    have h2 : ¬(2 * m + N + 1 + j.val < 2 * m) := by omega
    have h3 : ¬(2 * m + N + 1 + j.val < 2 * m + N) := by omega
    have h4 : ¬(2 * m + N + 1 + j.val < 2 * m + N + 1) := by omega
    have h5 : 2 * m + N + 1 + j.val < 2 * m + N + 1 + liaRam.numBound := by omega
    simp only [bound, h1, h2, h3, h4, h5, ↓reduceDIte]
    exact congrArg (fun k => (wRamI k : K)) (Fin.ext (by dsimp; omega))
  have hval_liaX : ∀ j : Fin d, val (offLiaDiagX + j.val) = (xwI.1 j : K) := by
    intro j
    have hj : 2 * m + N + 1 + liaRam.numBound + j.val <
        (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offLiaDiagX + j.val = m + (2 * m + N + 1 + liaRam.numBound + j.val) := by
      dsimp [offLiaDiagX, offLiaRam, offR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N + 1 + liaRam.numBound + j.val < m) := by omega
    have h2 : ¬(2 * m + N + 1 + liaRam.numBound + j.val < 2 * m) := by omega
    have h3 : ¬(2 * m + N + 1 + liaRam.numBound + j.val < 2 * m + N) := by omega
    have h4 : ¬(2 * m + N + 1 + liaRam.numBound + j.val < 2 * m + N + 1) := by omega
    have h5 : ¬(2 * m + N + 1 + liaRam.numBound + j.val < 2 * m + N + 1 + liaRam.numBound) :=
      by omega
    have h6 : 2 * m + N + 1 + liaRam.numBound + j.val <
        2 * m + N + 1 + liaRam.numBound + d := by omega
    simp only [bound, h1, h2, h3, h4, h5, h6, ↓reduceDIte]
    exact congrArg (fun k => (xwI.1 k : K)) (Fin.ext (by dsimp; omega))
  have hval_liaW : ∀ j : Fin bI, val (offLiaDiagW + j.val) = (xwI.2 j : K) := by
    intro j
    have hj : 2 * m + N + 1 + liaRam.numBound + d + j.val <
        (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offLiaDiagW + j.val = m + (2 * m + N + 1 + liaRam.numBound + d + j.val) := by
      dsimp [offLiaDiagW, offLiaDiagX, offLiaRam, offR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N + 1 + liaRam.numBound + d + j.val < m) := by omega
    have h2 : ¬(2 * m + N + 1 + liaRam.numBound + d + j.val < 2 * m) := by omega
    have h3 : ¬(2 * m + N + 1 + liaRam.numBound + d + j.val < 2 * m + N) := by omega
    have h4 : ¬(2 * m + N + 1 + liaRam.numBound + d + j.val < 2 * m + N + 1) := by omega
    have h5 : ¬(2 * m + N + 1 + liaRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound) := by omega
    have h6 : ¬(2 * m + N + 1 + liaRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound + d) := by omega
    have h7 : 2 * m + N + 1 + liaRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI := by omega
    simp only [bound, h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte]
    exact congrArg (fun k => (xwI.2 k : K)) (Fin.ext (by dsimp; omega))
  have hval_lraRam : ∀ j : Fin lraRam.numBound, val (offLraRam + j.val) = wRamR j := by
    intro j
    have hj : 2 * m + N + 1 + liaRam.numBound + d + bI + j.val <
        (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offLraRam + j.val =
        m + (2 * m + N + 1 + liaRam.numBound + d + bI + j.val) := by
      dsimp [offLraRam, offLiaDiagW, offLiaDiagX, offLiaRam, offR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val < m) := by omega
    have h2 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val < 2 * m) := by omega
    have h3 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val < 2 * m + N) := by omega
    have h4 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val < 2 * m + N + 1) := by omega
    have h5 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val <
        2 * m + N + 1 + liaRam.numBound) := by omega
    have h6 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val <
        2 * m + N + 1 + liaRam.numBound + d) := by omega
    have h7 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI) := by omega
    have h8 : 2 * m + N + 1 + liaRam.numBound + d + bI + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound := by omega
    simp only [bound, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceDIte]
    exact congrArg wRamR (Fin.ext (by dsimp; omega))
  have hval_lraX : ∀ j : Fin d, val (offLraDiagX + j.val) = xwR.1 j := by
    intro j
    have hj : 2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offLraDiagX + j.val =
        m + (2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val) := by
      dsimp [offLraDiagX, offLraRam, offLiaDiagW, offLiaDiagX, offLiaRam, offR]; omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val < m) :=
      by omega
    have h2 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val < 2 * m) :=
      by omega
    have h3 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N) := by omega
    have h4 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N + 1) := by omega
    have h5 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N + 1 + liaRam.numBound) := by omega
    have h6 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N + 1 + liaRam.numBound + d) := by omega
    have h7 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI) := by omega
    have h8 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound) := by omega
    have h9 : 2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d := by omega
    simp only [bound, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceDIte]
    exact congrArg xwR.1 (Fin.ext (by dsimp; omega))
  have hval_lraW : ∀ j : Fin bR, val (offLraDiagW + j.val) = xwR.2 j := by
    intro j
    have hj : 2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        (elimRamseyLIRA inp).boundSorts.length := by rw [hlenB]; omega
    have heq : offLraDiagW + j.val =
        m + (2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val) := by
      dsimp [offLraDiagW, offLraDiagX, offLraRam, offLiaDiagW, offLiaDiagX, offLiaRam, offR]
      omega
    dsimp only [val]
    rw [heq, extend2_right z bound hj]
    have h1 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val < m) :=
      by omega
    have h2 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m) := by omega
    have h3 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N) := by omega
    have h4 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N + 1) := by omega
    have h5 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound) := by omega
    have h6 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound + d) := by omega
    have h7 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI) := by omega
    have h8 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound) := by omega
    have h9 : ¬(2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d + j.val <
        2 * m + N + 1 + liaRam.numBound + d + bI + lraRam.numBound + d) := by omega
    simp only [bound, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceDIte]
    exact congrArg xwR.2 (Fin.ext (by dsimp; omega))
  refine ⟨hzS, bound, hboundS, ?_⟩
  change BoolFormula.eval (LIRAAtom.eval val) _
  simp only [elimRamseyLIRA_body,
    BoolFormula.eval_atom,       BoolFormula.eval_and, BoolFormula.eval_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BoolFormula.eval_conjList]
    intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨i, hi, rfl⟩ := hψ
    rw [List.mem_range] at hi
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_and,         LIRAAtom.eval_eq,
      LIRATerm.eval_var, LIRATerm.eval_add,
          LIRATerm.eval_floor]
    change val (offZI + i) = (⌊val i⌋ : K) ∧ val (offZI + i) + val (offZR + i) = val i
    rw [hval_zI ⟨i, hi⟩, hval_zR ⟨i, hi⟩, hval_z ⟨i, hi⟩]
    exact ⟨rfl, hz_sum ⟨i, hi⟩⟩
  · rw [BoolFormula.eval_conjList]
    intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨k, hk, rfl⟩ := hψ
    rw [List.mem_range] at hk
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_or,         LIRAAtom.eval_eq,
      LIRATerm.eval_const, LIRATerm.eval_var,           Int.cast_zero, Int.cast_one]
    change val (offQ + k) = 0 ∨ val (offQ + k) = 1
    rw [hval_q ⟨k, hk⟩]
    cases col ⟨k, hk⟩ <;> simp
  · simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
    Int.cast_zero, Int.cast_one]
    change val offR = 0 ∨ val offR = 1
    rw [hval_r]
    cases rBit <;> simp
  · refine (eval_mapAtomsIdx_congr
        (fun k _ => k) (fun k _ => LIRAAtom.eq (.var (offQ + k)) (.const 1))
        (fun k => if hk : k < (mixedDecompNNF inp).atoms.length then col ⟨k, hk⟩ = true else False)
        (LIRAAtom.eval val) nnf fun k hk => ?_).mp hsig
    have hkM : k < (mixedDecompNNF inp).atoms.length := hk
    simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
      Int.cast_one, hkM, ↓reduceDIte]
    have hq := hval_q ⟨k, hk⟩
    change val (offQ + k) = if col ⟨k, hkM⟩ = true then 1 else 0 at hq
    change col ⟨k, hkM⟩ = true ↔ val (offQ + k) = 1
    rw [hq]
    cases col ⟨k, hkM⟩ <;> simp
  · have hN_eq : (mixedDecompNNF inp).atoms.length = N := rfl
    rcases hI with hram | ⟨hr1, hdiag⟩
    · left
      rw [eval_map_unitLinAtomToLIRA _ val huLiaRam]
      have hram' : liaRam.Sat ℤ (Fin.append zI (fun k => if col k then 1 else 0)) := hram
      have hspec : liaRam.body.eval (LinAtom.eval
          (extend2 (Fin.append zI (fun k => if col k then 1 else 0)) wRamI)) := by
        simp only [wRamI, hram', ↓reduceDIte]
        exact Classical.choose_spec hram'
      have hfun : (val ∘ renMixedRam m N liaRam.numBound offZI offQ offLiaRam offZero) =
          fun idx => ((extend2
            (Fin.append zI (fun k => if col k then 1 else 0)) wRamI idx : ℤ) : K) :=
        comp_renMixedRam_eq_intCast_extend2 val offZI offQ offLiaRam offZero zI
          (fun k => if col k then 1 else 0) wRamI hval_zI
          (fun k => by
            have hq := hval_q k
            change val (offQ + k.val) = if col k = true then 1 else 0 at hq
            rw [hq]; cases col k <;> simp)
          hval_liaRam hval_zero
      change liaRam.body.eval (LinAtom.eval (val ∘
        renMixedRam m N liaRam.numBound offZI offQ offLiaRam offZero))
      rw [hfun]
      exact (eval_boolFormula_intCast liaRam.body _).mpr hspec
    · right
      refine ⟨?_, ?_⟩
      · simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
        Int.cast_one]
        change val offR = 1
        rw [hval_r, hr1]; rfl
      · rw [eval_map_unitLinAtomToLIRA _ val huLiaDiag]
        have hdiag' : ∃ xI : Fin d → ℤ, liaRel col xI xI := hdiag
        have hspec : liaInp.body.eval (LinAtom.eval
            (extend4 xwI.1 xwI.1 (Fin.append zI (fun k => if col k then 1 else 0)) xwI.2)) := by
          simp only [xwI, hdiag', ↓reduceDIte]
          exact Classical.choose_spec (Classical.choose_spec hdiag')
        have hfun : (val ∘ renMixedDiag d m N bI offLiaDiagX offZI offQ offLiaDiagW offZero) =
            fun idx => ((extend4 xwI.1 xwI.1 (Fin.append zI (fun k => if col k then 1 else 0))
              xwI.2 idx : ℤ) : K) :=
          comp_renMixedDiag_eq_intCast_extend4 val offLiaDiagX offZI offQ offLiaDiagW offZero
            xwI.1 zI (fun k => if col k then 1 else 0) xwI.2 hval_liaX hval_zI
            (fun k => by
              have hq := hval_q k
              change val (offQ + k.val) = if col k = true then 1 else 0 at hq
              rw [hq]; cases col k <;> simp)
            hval_liaW hval_zero
        change liaInp.body.eval (LinAtom.eval (val ∘
          renMixedDiag d m N bI offLiaDiagX offZI offQ offLiaDiagW offZero))
        rw [hfun]
        exact (eval_boolFormula_intCast liaInp.body _).mpr hspec
  · have hN_eq : (mixedDecompNNF inp).atoms.length = N := rfl
    rcases hR with hram | ⟨hr0, hdiag⟩
    · left
      rw [eval_map_unitLinAtomToLIRA _ val huLraRam]
      have hram' : lraRam.Sat K (Fin.append zR (fun k => if col k then 1 else 0)) := hram
      have hspec : lraRam.body.eval (LinAtom.eval
          (extend2 (Fin.append zR (fun k => if col k then 1 else 0)) wRamR)) := by
        simp only [wRamR, hram', ↓reduceDIte]
        exact Classical.choose_spec hram'
      have hfun : (val ∘ renMixedRam m N lraRam.numBound offZR offQ offLraRam offZero) =
          extend2 (Fin.append zR (fun k => if col k then 1 else 0)) wRamR :=
        comp_renMixedRam_eq_extend2 val offZR offQ offLraRam offZero zR
          (fun k => if col k then 1 else 0) wRamR hval_zR hval_q hval_lraRam hval_zero
      change lraRam.body.eval (LinAtom.eval (val ∘
        renMixedRam m N lraRam.numBound offZR offQ offLraRam offZero))
      rwa [hfun]
    · right
      refine ⟨?_, ?_⟩
      · simp only [LIRAAtom.eval_eq, LIRATerm.eval_const, LIRATerm.eval_var,
        Int.cast_zero]
        change val offR = 0
        rw [hval_r, hr0]; rfl
      · rw [eval_map_unitLinAtomToLIRA _ val huLraDiag]
        have hdiag' : ∃ xR : Fin d → K, lraRel col xR xR := hdiag
        have hspec : lraInp.body.eval (LinAtom.eval
            (extend4 xwR.1 xwR.1 (Fin.append zR (fun k => if col k then 1 else 0)) xwR.2)) := by
          simp only [xwR, hdiag', ↓reduceDIte]
          exact Classical.choose_spec (Classical.choose_spec hdiag')
        have hfun : (val ∘ renMixedDiag d m N bR offLraDiagX offZR offQ offLraDiagW offZero) =
            extend4 xwR.1 xwR.1 (Fin.append zR (fun k => if col k then 1 else 0)) xwR.2 :=
          comp_renMixedDiag_eq_extend4 val offLraDiagX offZR offQ offLraDiagW offZero
            xwR.1 zR (fun k => if col k then 1 else 0) xwR.2 hval_lraX hval_zR hval_q hval_lraW
            hval_zero
        change lraInp.body.eval (LinAtom.eval (val ∘
          renMixedDiag d m N bR offLraDiagX offZR offQ offLraDiagW offZero))
        rwa [hfun]

/-- Uniform semantic equivalence of `elimRamseyLIRA` over any field `K` (`ℝ` or `ℚ`) for which
`elimRamseyLRA` is sound and complete. -/
theorem elimRamseyLIRA_sat_iff_of_lra {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K]
    (hLRA : ∀ (r : RamseyLinInput) (zK : Fin r.numFree → K),
      (elimRamseyLRA r).Sat K zK ↔ r.Holds K zK)
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → K) :
    (elimRamseyLIRA inp).Sat K z ↔ inp.Holds K z := by
  rw [mixed_step2 hLRA inp z]
  exact ⟨mixed_sat_fwd inp z, mixed_sat_bwd inp z⟩

/-- **Theorem `thm:mixed-main`** (semantic equivalence over `ℝ`, `main.tex:1743-1783`):
`elimRamseyLIRA inp` is satisfied at `z` over `ℝ` iff `inp.Holds ℝ z`. -/
theorem elimRamseyLIRA_sat_iff_real (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → ℝ) :
    (elimRamseyLIRA inp).Sat ℝ z ↔ inp.Holds ℝ z :=
  elimRamseyLIRA_sat_iff_of_lra elimRamseyLRA_sat_iff_real inp z

/-- **Theorem `thm:mixed-rational-main`** (semantic equivalence over `ℚ`, `main.tex:1800-1809`):
`elimRamseyLIRA inp` is satisfied at `z` over `ℚ` iff `inp.Holds ℚ z`. -/
theorem elimRamseyLIRA_sat_iff_rat (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → ℚ) :
    (elimRamseyLIRA inp).Sat ℚ z ↔ inp.Holds ℚ z :=
  elimRamseyLIRA_sat_iff_of_lra elimRamseyLRA_sat_iff_rat inp z


end Papers.arxiv_2311_04031
