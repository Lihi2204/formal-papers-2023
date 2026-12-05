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

public import Papers.arxiv_2311_04031.LIRA.Decomposition
public import Papers.arxiv_2311_04031.QE.RamseyExistsLRA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Eliminating Existential Quantifiers under Ramsey in Mixed LIRA (`thm:qe-mixed`)

This module formalizes **Theorem `thm:qe-mixed`** (`main.tex:840-848`, proof `main.tex:1019-1060`):
for any existential LIRA formula `∃ w : φ(x, y, w, z)` over any linearly ordered floor field `K`
(covering both `ℝ` and `ℚ`),

  `∃^ram x, y : ∃ w : φ(x, y, w, z)`
    `↔ ∃^ram (x, v₁, v₂), (y, w₁, w₂) : φ(x, y, v₁ + w₂, z) ∧ x ≠ y`

where `v₁, v₂, w₁, w₂` respect the same sort mask (`inp.boundSorts`) as `w`.

The proof combines `decomposeLIRA` (`lem:decomposition`), Ramsey coloring over the finite atom
truth-table of the decomposed body, `hasInfiniteClique_prod_iff` (handling all three cases:
both integer and real parts varying, integer varying with constant real part, and real varying
with constant integer part), `ramsey_exists_presburger` (`thm:qe-presburger`), and
`ramsey_exists_real` (`thm:qe-real`).

## Main results

* `Papers.arxiv_2311_04031.ramsey_exists_mixed`: **Theorem `thm:qe-mixed`** uniformly over any
  linearly ordered floor field `K` (`ℝ` and `ℚ`).
-/

public section

namespace Papers.arxiv_2311_04031

private theorem respectsSorts_add {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    {sorts : List Bool} {u v : Fin sorts.length → R}
    (hu : RespectsSorts sorts u) (hv : RespectsSorts sorts v) :
    RespectsSorts sorts (u + v) := by
  intro i hi
  have h1 := hu i hi
  have h2 := hv i hi
  change (⌊u i + v i⌋ : R) = u i + v i
  rw [← h1, ← h2]
  have hcast : ((⌊u i⌋ : R) + (⌊v i⌋ : R)) = ((⌊u i⌋ + ⌊v i⌋ : ℤ) : R) := by push_cast; rfl
  rw [hcast, Int.floor_intCast]

private def pack4 {α : Type*} {d m n : ℕ}
    (x y : Fin d → α) (z : Fin m → α) (w : Fin n → α) :
    Fin (d + d + m + n) → α := fun i =>
  if h1 : i.val < d then x ⟨i.val, h1⟩
  else if h2 : i.val - d < d then y ⟨i.val - d, h2⟩
  else if h3 : i.val - 2 * d < m then z ⟨i.val - 2 * d, h3⟩
  else w ⟨i.val - (2 * d + m), by omega⟩

private theorem extend2_pack4_eq_extend4 {α : Type*} [Zero α] {d m n b : ℕ}
    (x y : Fin d → α) (z : Fin m → α) (w : Fin n → α) (u : Fin b → α) :
    extend2 (pack4 x y z w) u = extend4 x y z (Fin.append w u) := by
  funext i
  by_cases h1 : i < d
  · have hlt : i < d + d + m + n := by omega
    rw [extend2_left _ _ hlt, extend4_x _ _ _ _ h1]
    simp [pack4, h1]
  · by_cases h2 : i - d < d
    · have hlt : i < d + d + m + n := by omega
      have hi : d + (i - d) = i := by omega
      rw [extend2_left _ _ hlt]
      conv_rhs => rw [← hi]
      rw [extend4_y _ _ _ _ h2]
      simp [pack4, h1, h2]
    · by_cases h3 : i - 2 * d < m
      · have hlt : i < d + d + m + n := by omega
        have hi : 2 * d + (i - 2 * d) = i := by omega
        rw [extend2_left _ _ hlt]
        conv_rhs => rw [← hi]
        rw [extend4_z _ _ _ _ h3]
        simp [pack4, h1, h2, h3]
      · by_cases h4 : i - (2 * d + m) < n
        · have hlt : i < d + d + m + n := by omega
          have hi : 2 * d + m + (i - (2 * d + m)) = i := by omega
          rw [extend2_left _ _ hlt]
          conv_rhs => rw [← hi]
          rw [extend4_w _ _ _ _ (by omega : i - (2 * d + m) < n + b)]
          simp only [pack4, h1, h2, h3, ↓reduceDIte]
          have hidx : (⟨i - (2 * d + m), by omega⟩ : Fin (n + b)) =
              Fin.castAdd b ⟨i - (2 * d + m), h4⟩ := rfl
          rw [hidx, Fin.append_left]
        · by_cases h5 : i - (2 * d + m + n) < b
          · have hi1 : (d + d + m + n) + (i - (2 * d + m + n)) = i := by omega
            have hi2 : 2 * d + m + (i - (2 * d + m)) = i := by omega
            conv_lhs => rw [← hi1]
            rw [extend2_right _ _ h5]
            conv_rhs => rw [← hi2]
            rw [extend4_w _ _ _ _ (by omega : i - (2 * d + m) < n + b)]
            have hidx : (⟨i - (2 * d + m), by omega⟩ : Fin (n + b)) =
                Fin.natAdd n ⟨i - (2 * d + m + n), h5⟩ := by
              ext; simp; omega
            rw [hidx, Fin.append_right]
          · rw [extend2_ge _ _ (by omega), extend4_ge _ _ _ _ (by omega)]

private theorem extend2_pack4_zero_eq_extend4 {α : Type*} [Zero α] {d m n : ℕ}
    (x y : Fin d → α) (z : Fin m → α) (w : Fin n → α) :
    extend2 (pack4 x y z w) (Fin.elim0 : Fin 0 → α) = extend4 x y z w := by
  have h := extend2_pack4_eq_extend4 x y z w (Fin.elim0 : Fin 0 → α)
  rw [h]
  funext i
  by_cases h1 : i < d
  · rw [extend4_x _ _ _ _ h1, extend4_x _ _ _ _ h1]
  · by_cases h2 : i < 2 * d
    · rw [extend4_of_y _ _ _ _ (by omega) (by omega), extend4_of_y _ _ _ _ (by omega) (by omega)]
    · by_cases h3 : i < 2 * d + m
      · rw [extend4_of_z _ _ _ _ (by omega) (by omega),
          extend4_of_z _ _ _ _ (by omega) (by omega)]
      · by_cases h4 : i < 2 * d + m + n
        · rw [extend4_of_w _ _ _ _ (by omega) (by omega),
            extend4_of_w _ _ _ _ (by omega) (by omega)]
          exact Fin.append_left w Fin.elim0 ⟨i - (2 * d + m), by omega⟩
        · rw [extend4_ge _ _ _ _ (by omega), extend4_ge _ _ _ _ (by omega)]

private theorem pack4_cast {R : Type*} [CommRing R] {d m n : ℕ}
    (xI yI : Fin d → ℤ) (zI : Fin m → ℤ) (wI : Fin n → ℤ)
    (xR yR : Fin d → R) (zR : Fin m → R) (wR : Fin n → R) :
    (fun i => ((pack4 xI yI zI wI i : ℤ) : R) + pack4 xR yR zR wR i) =
      pack4 (fun i => (xI i : R) + xR i) (fun i => (yI i : R) + yR i)
        (fun i => (zI i : R) + zR i) (fun i => (wI i : R) + wR i) := by
  funext i
  simp only [pack4]
  split_ifs <;> rfl

private theorem respectsSorts_pack4_iff {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    {ds fs bs : List Bool}
    (x y : Fin ds.length → R) (z : Fin fs.length → R) (w : Fin bs.length → R) :
    RespectsSorts (ds ++ ds ++ fs ++ bs)
      (fun i => pack4 x y z w ⟨i.val, by simpa only [List.length_append] using i.isLt⟩) ↔
      RespectsSorts ds x ∧ RespectsSorts ds y ∧ RespectsSorts fs z ∧ RespectsSorts bs w := by
  let d := ds.length
  let m := fs.length
  let n := bs.length
  have hlen : (ds ++ ds ++ fs ++ bs).length = d + d + m + n := by
    simp only [List.length_append, d, m, n]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have h0 := h ⟨i.val, by omega⟩
      have hg : (ds ++ ds ++ fs ++ bs)[i.val]'(by omega) = ds[i.val] := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left i.isLt]
      simpa [pack4, i.isLt, hg, hi] using h0
    · have h0 := h ⟨d + i.val, by omega⟩
      have hg : (ds ++ ds ++ fs ++ bs)[d + i.val]'(by omega) = ds[i.val] := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        simp [d]
      have h1 : ¬d + i.val < d := by omega
      have h2 : d + i.val - d < d := by omega
      simpa [pack4, d, h1, h2, hg, hi] using h0
    · have h0 := h ⟨2 * d + i.val, by omega⟩
      have hg : (ds ++ ds ++ fs ++ bs)[2 * d + i.val]'(by omega) = fs[i.val] := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1; simp only [List.length_append, d]; omega
      have h1 : ¬2 * d + i.val < d := by omega
      have h2 : ¬2 * d + i.val - d < d := by omega
      have h3 : 2 * d + i.val - 2 * d < m := by omega
      have h0' := h0 (by rw [hg]; exact hi)
      simpa [pack4, d, m, h1, h2, h3] using h0'
    · have h0 := h ⟨2 * d + m + i.val, by omega⟩
      have hg : (ds ++ ds ++ fs ++ bs)[2 * d + m + i.val]'(by omega) = bs[i.val] := by
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1; simp only [List.length_append, d, m]; omega
      have h1 : ¬2 * d + m + i.val < d := by omega
      have h2 : ¬2 * d + m + i.val - d < d := by omega
      have h3 : ¬2 * d + m + i.val - 2 * d < m := by omega
      have h0' := h0 (by rw [hg]; exact hi)
      simpa [pack4, d, m, h1, h2, h3] using h0'
  · rintro ⟨hx, hy, hz, hw⟩ i hi
    simp only [pack4]
    split_ifs with h1 h2 h3
    · have hg : (ds ++ ds ++ fs ++ bs)[i.val] = ds[i.val]'h1 := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left h1]
      rw [hg] at hi
      exact hx ⟨i.val, h1⟩ hi
    · have hg : (ds ++ ds ++ fs ++ bs)[i.val] = ds[i.val - d]'h2 := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega)]
      rw [hg] at hi
      exact hy ⟨i.val - d, h2⟩ hi
    · have hg : (ds ++ ds ++ fs ++ bs)[i.val] = fs[i.val - 2 * d]'h3 := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1; simp only [List.length_append, d]; omega
      rw [hg] at hi
      exact hz ⟨i.val - 2 * d, h3⟩ hi
    · have h4 : i.val - (2 * d + m) < n := by omega
      have hg : (ds ++ ds ++ fs ++ bs)[i.val] = bs[i.val - (2 * d + m)]'h4 := by
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1; simp only [List.length_append, d, m]; omega
      rw [hg] at hi
      exact hw ⟨i.val - (2 * d + m), h4⟩ hi

private theorem intCast_add_frac_injective {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] {a₁ a₂ : ℤ} {r₁ r₂ : R}
    (hr₁ : 0 ≤ r₁ ∧ r₁ < 1) (hr₂ : 0 ≤ r₂ ∧ r₂ < 1)
    (heq : (a₁ : R) + r₁ = (a₂ : R) + r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  have hfl₁ : ⌊(a₁ : R) + r₁⌋ = a₁ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hr₁.1, hr₁.2⟩, add_zero]
  have hfl₂ : ⌊(a₂ : R) + r₂⌋ = a₂ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hr₂.1, hr₂.2⟩, add_zero]
  have ha : a₁ = a₂ := by rw [← hfl₁, heq, hfl₂]
  subst ha
  exact ⟨rfl, add_left_cancel heq⟩

/-- **Theorem `thm:qe-mixed`** (`main.tex:840-848`, proof `main.tex:1019-1060`):
For any existential LIRA formula `∃ w : body(x, y, z, w)` over a linearly ordered floor field `K`
(covering both `ℝ` and `ℚ`), eliminating `∃ w` under a Ramsey quantifier by splitting
`w = v₁ + w₂` is equivalent, where `v₁, v₂, w₁, w₂` respect `inp.boundSorts`. -/
theorem ramsey_exists_mixed {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → K) :
    inp.Holds K z ↔
    RespectsSorts inp.freeSorts z ∧
    HasInfiniteClique (fun p q :
        {v : Fin inp.dimSorts.length → K // RespectsSorts inp.dimSorts v} ×
        {v : Fin inp.boundSorts.length → K // RespectsSorts inp.boundSorts v} ×
        {v : Fin inp.boundSorts.length → K // RespectsSorts inp.boundSorts v} =>
      inp.body.eval (LIRAAtom.eval (extend4 p.1.1 q.1.1 z (p.2.1.1 + q.2.2.1))) ∧ p.1 ≠ q.1) := by
  classical
  constructor
  · rintro ⟨hz_sort, hcl⟩
    refine ⟨hz_sort, ?_⟩
    let d := inp.dimSorts.length
    let m := inp.freeSorts.length
    let n := inp.boundSorts.length
    let allSorts : List Bool := inp.dimSorts ++ inp.dimSorts ++ inp.freeSorts ++ inp.boundSorts
    have hall_len : allSorts.length = d + d + m + n := by
      simp only [allSorts, List.length_append, d, m, n]
    let φ : ExLIRAFormula := ⟨allSorts, [], inp.body⟩
    have hφ_len : φ.freeSorts.length = d + d + m + n := hall_len
    let ψ : ExDecompFormula := decomposeLIRA φ
    have hψ_nf : ψ.numFree = allSorts.length := rfl
    have hψ_len : ψ.numFree = d + d + m + n := hψ_nf.trans hall_len
    let bI := ψ.numBoundInt
    let bR := ψ.numBoundReal
    have hbI : bI = (decomposeLIRA φ).numBoundInt := rfl
    have hbR : bR = (decomposeLIRA φ).numBoundReal := rfl
    let zI : Fin m → ℤ := fun i => ⌊z i⌋
    let zR : Fin m → K := fun i => z i - (⌊z i⌋ : K)
    have hz_fr : ∀ i : Fin m, 0 ≤ zR i ∧ zR i < 1 := fun i =>
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hz_sum : (fun i => (zI i : K) + zR i) = z := by
      funext i; simp only [zI, zR]; ring
    -- Bridge `ψ.body` evaluation to `inp.body` + sort + fractional constraints
    have hdecomp_sat : ∀ (xI yI : Fin d → ℤ) (wI : Fin n → ℤ) (uI : Fin bI → ℤ)
        (xR yR : Fin d → K) (wR : Fin n → K) (uR : Fin bR → K),
        ψ.body.eval (DecompAtom.eval (extend4 xI yI zI (Fin.append wI uI))
          (extend4 xR yR zR (Fin.append wR uR))) →
        (∀ i : Fin d, 0 ≤ xR i ∧ xR i < 1) ∧
        (∀ i : Fin d, 0 ≤ yR i ∧ yR i < 1) ∧
        (∀ i : Fin n, 0 ≤ wR i ∧ wR i < 1) ∧
        RespectsSorts inp.dimSorts (fun i => (xI i : K) + xR i) ∧
        RespectsSorts inp.dimSorts (fun i => (yI i : K) + yR i) ∧
        RespectsSorts inp.boundSorts (fun i => (wI i : K) + wR i) ∧
        inp.body.eval (LIRAAtom.eval
          (extend4 (fun i => (xI i : K) + xR i) (fun i => (yI i : K) + yR i) z
            (fun i => (wI i : K) + wR i))) := by
      intro xI yI wI uI xR yR wR uR hbody
      let fI : Fin ψ.numFree → ℤ := fun i => pack4 xI yI zI wI ⟨i.val, by omega⟩
      let fR : Fin ψ.numFree → K := fun i => pack4 xR yR zR wR ⟨i.val, by omega⟩
      have hExtI : extend2 fI uI = extend4 xI yI zI (Fin.append wI uI) := by
        rw [← extend2_pack4_eq_extend4]
        funext i
        by_cases h : i < d + d + m + n
        · have h' : i < ψ.numFree := by omega
          rw [extend2_left _ _ h', extend2_left _ _ h]
        · have h' : ¬i < ψ.numFree := by omega
          by_cases hb : i - (d + d + m + n) < bI
          · have hb' : i - ψ.numFree < bI := by omega
            have hi1 : ψ.numFree + (i - ψ.numFree) = i := by omega
            have hi2 : (d + d + m + n) + (i - (d + d + m + n)) = i := by omega
            conv_lhs => rw [← hi1]
            conv_rhs => rw [← hi2]
            rw [extend2_right _ _ hb', extend2_right _ _ hb]
            congr 1; ext; dsimp; omega
          · rw [extend2_ge _ _ (by omega), extend2_ge _ _ (by omega)]
      have hExtR : extend2 fR uR = extend4 xR yR zR (Fin.append wR uR) := by
        rw [← extend2_pack4_eq_extend4]
        funext i
        by_cases h : i < d + d + m + n
        · have h' : i < ψ.numFree := by omega
          rw [extend2_left _ _ h', extend2_left _ _ h]
        · by_cases hb : i - (d + d + m + n) < bR
          · have hb' : i - ψ.numFree < bR := by omega
            have hi1 : ψ.numFree + (i - ψ.numFree) = i := by omega
            have hi2 : (d + d + m + n) + (i - (d + d + m + n)) = i := by omega
            conv_lhs => rw [← hi1]
            conv_rhs => rw [← hi2]
            rw [extend2_right _ _ hb', extend2_right _ _ hb]
            congr 1; ext; dsimp; omega
          · rw [extend2_ge _ _ (by omega), extend2_ge _ _ (by omega)]
      have hsat_ψ : ψ.Sat K fI fR := ⟨uI, uR, by rwa [hExtI, hExtR]⟩
      obtain ⟨hfr, hsorts, w0, _, hbody_φ⟩ := (decomposeLIRA_spec φ fI fR).mp hsat_ψ
      have hsum_eq : (fun i : Fin allSorts.length => (fI i : K) + fR i) =
          (fun i : Fin allSorts.length =>
            pack4 (fun j => (xI j : K) + xR j) (fun j => (yI j : K) + yR j) z
              (fun j => (wI j : K) + wR j) ⟨i.val, by omega⟩) := by
        funext i
        dsimp only [fI, fR]
        rw [← hz_sum]
        exact congrFun (pack4_cast xI yI zI wI xR yR zR wR) ⟨i.val, by omega⟩
      rw [hsum_eq] at hsorts hbody_φ
      obtain ⟨hsx, hsy, _, hsw⟩ := (respectsSorts_pack4_iff _ _ _ _).mp hsorts
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, hsx, hsy, hsw, ?_⟩
      · simpa [fR, pack4, i.isLt] using hfr ⟨i.val, by omega⟩
      · have h1 : ¬d + i.val < d := by omega
        have h2 : d + i.val - d < d := by omega
        simpa [fR, pack4, h1, h2] using hfr ⟨d + i.val, by omega⟩
      · have h1 : ¬2 * d + m + i.val < d := by omega
        have h2 : ¬2 * d + m + i.val - d < d := by omega
        have h3 : ¬2 * d + m + i.val - 2 * d < m := by omega
        simpa [fR, pack4, h1, h2, h3] using hfr ⟨2 * d + m + i.val, by omega⟩
      · have hext0 : extend2 (fun i : Fin allSorts.length =>
            pack4 (fun j => (xI j : K) + xR j) (fun j => (yI j : K) + yR j) z
              (fun j => (wI j : K) + wR j) ⟨i.val, by omega⟩) w0 =
            extend4 (fun j => (xI j : K) + xR j) (fun j => (yI j : K) + yR j) z
              (fun j => (wI j : K) + wR j) := by
          rw [← extend2_pack4_zero_eq_extend4]
          funext i
          by_cases h : i < d + d + m + n
          · rw [extend2_left _ _ (by omega : i < allSorts.length), extend2_left _ _ h]
          · rw [extend2_ge _ _ (by omega : allSorts.length + 0 ≤ i),
              extend2_ge _ _ (by omega : (d + d + m + n) + 0 ≤ i)]
        simpa only [φ, hext0] using hbody_φ
    -- Step 1: Decompose each clique edge and Ramsey-color by exact truth values of `ψ.body.atoms`
    obtain ⟨a, ha_inj, ha_edge⟩ := hcl
    have hdecomp_edge : ∀ ⦃i j : ℕ⦄, i < j →
        ∃ (wI : Fin n → ℤ) (uI : Fin bI → ℤ) (wR : Fin n → K) (uR : Fin bR → K),
          ψ.body.eval (DecompAtom.eval
            (extend4 (fun l => ⌊(a i).1 l⌋) (fun l => ⌊(a j).1 l⌋) zI (Fin.append wI uI))
            (extend4 (fun l => (a i).1 l - (⌊(a i).1 l⌋ : K))
              (fun l => (a j).1 l - (⌊(a j).1 l⌋ : K)) zR (Fin.append wR uR))) := by
      intro i j hij
      obtain ⟨w, hw_sort, hbody⟩ := ha_edge hij
      let wI : Fin n → ℤ := fun l => ⌊w l⌋
      let wR : Fin n → K := fun l => w l - (⌊w l⌋ : K)
      let xI : Fin d → ℤ := fun l => ⌊(a i).1 l⌋
      let xR : Fin d → K := fun l => (a i).1 l - (⌊(a i).1 l⌋ : K)
      let yI : Fin d → ℤ := fun l => ⌊(a j).1 l⌋
      let yR : Fin d → K := fun l => (a j).1 l - (⌊(a j).1 l⌋ : K)
      let fI : Fin ψ.numFree → ℤ := fun l => pack4 xI yI zI wI ⟨l.val, by omega⟩
      let fR : Fin ψ.numFree → K := fun l => pack4 xR yR zR wR ⟨l.val, by omega⟩
      have hsat_φ : φ.Sat K (fun l => (fI l : K) + fR l) := by
        have hsum_eq : (fun l : Fin allSorts.length => (fI l : K) + fR l) =
            (fun l : Fin allSorts.length => pack4 (a i).1 (a j).1 z w ⟨l.val, by omega⟩) := by
          funext l
          dsimp only [fI, fR]
          have hx : (fun r => (xI r : K) + xR r) = (a i).1 := by funext r; simp [xI, xR]
          have hy : (fun r => (yI r : K) + yR r) = (a j).1 := by funext r; simp [yI, yR]
          have hw' : (fun r => (wI r : K) + wR r) = w := by funext r; simp [wI, wR]
          rw [← hx, ← hy, ← hz_sum, ← hw']
          exact congrFun (pack4_cast xI yI zI wI xR yR zR wR) ⟨l.val, by omega⟩
        rw [hsum_eq]
        refine ⟨(respectsSorts_pack4_iff (a i).1 (a j).1 z w).mpr
            ⟨(a i).2, (a j).2, hz_sort, hw_sort⟩, Fin.elim0, fun l => Fin.elim0 l, ?_⟩
        have hext0 : extend2 (fun l : Fin allSorts.length =>
            pack4 (a i).1 (a j).1 z w ⟨l.val, by omega⟩) (Fin.elim0 : Fin 0 → K) =
            extend4 (a i).1 (a j).1 z w := by
          rw [← extend2_pack4_zero_eq_extend4]
          funext r
          by_cases h : r < d + d + m + n
          · rw [extend2_left _ _ (by omega : r < allSorts.length), extend2_left _ _ h]
          · rw [extend2_ge _ _ (by omega : allSorts.length + 0 ≤ r),
              extend2_ge _ _ (by omega : (d + d + m + n) + 0 ≤ r)]
        simpa only [φ, hext0] using hbody
      have hfr : ∀ l : Fin allSorts.length, 0 ≤ fR l ∧ fR l < 1 := by
        intro l
        dsimp only [fR, pack4]
        split_ifs <;>
        · refine ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      obtain ⟨uI, uR, hu⟩ := (decomposeLIRA_spec φ fI fR).mpr ⟨hfr, hsat_φ⟩
      refine ⟨wI, uI, wR, uR, ?_⟩
      have hExtI : extend2 fI uI = extend4 xI yI zI (Fin.append wI uI) := by
        rw [← extend2_pack4_eq_extend4]
        funext r
        by_cases h : r < d + d + m + n
        · rw [extend2_left _ _ (by omega : r < ψ.numFree), extend2_left _ _ h]
        · by_cases hb : r - (d + d + m + n) < bI
          · have hb' : r - ψ.numFree < bI := by omega
            have hi1 : ψ.numFree + (r - ψ.numFree) = r := by omega
            have hi2 : (d + d + m + n) + (r - (d + d + m + n)) = r := by omega
            conv_lhs => rw [← hi1]
            conv_rhs => rw [← hi2]
            rw [extend2_right _ _ hb', extend2_right _ _ hb]
            congr 1; ext; dsimp; omega
          · rw [extend2_ge _ _ (by omega), extend2_ge _ _ (by omega)]
      have hExtR : extend2 fR uR = extend4 xR yR zR (Fin.append wR uR) := by
        rw [← extend2_pack4_eq_extend4]
        funext r
        by_cases h : r < d + d + m + n
        · rw [extend2_left _ _ (by omega : r < ψ.numFree), extend2_left _ _ h]
        · by_cases hb : r - (d + d + m + n) < bR
          · have hb' : r - ψ.numFree < bR := by omega
            have hi1 : ψ.numFree + (r - ψ.numFree) = r := by omega
            have hi2 : (d + d + m + n) + (r - (d + d + m + n)) = r := by omega
            conv_lhs => rw [← hi1]
            conv_rhs => rw [← hi2]
            rw [extend2_right _ _ hb', extend2_right _ _ hb]
            congr 1; ext; dsimp; omega
          · rw [extend2_ge _ _ (by omega), extend2_ge _ _ (by omega)]
      rwa [← hExtI, ← hExtR]
    let witEdge : ∀ i j, i < j →
        (Fin n → ℤ) × (Fin bI → ℤ) × (Fin n → K) × (Fin bR → K) := fun i j hij =>
      let h := hdecomp_edge hij
      let wI := Classical.choose h
      let h1 := Classical.choose_spec h
      let uI := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let wR := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let uR := Classical.choose h3
      (wI, uI, wR, uR)
    have hwit_spec : ∀ ⦃i j : ℕ⦄ (hij : i < j),
        let t := witEdge i j hij
        ψ.body.eval (DecompAtom.eval
          (extend4 (fun l => ⌊(a i).1 l⌋) (fun l => ⌊(a j).1 l⌋) zI (Fin.append t.1 t.2.1))
          (extend4 (fun l => (a i).1 l - (⌊(a i).1 l⌋ : K))
            (fun l => (a j).1 l - (⌊(a j).1 l⌋ : K)) zR (Fin.append t.2.2.1 t.2.2.2))) := by
      intro i j hij
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hdecomp_edge hij))))
    let col : ℕ → ℕ → (Fin ψ.body.atoms.length → Bool) := fun i j =>
      if h : i < j then
        let t := witEdge i j h
        fun k => decide ((ψ.body.atoms[k.val]'k.isLt).eval
          (extend4 (fun l => ⌊(a i).1 l⌋) (fun l => ⌊(a j).1 l⌋) zI (Fin.append t.1 t.2.1))
          (extend4 (fun l => (a i).1 l - (⌊(a i).1 l⌋ : K))
            (fun l => (a j).1 l - (⌊(a j).1 l⌋ : K)) zR (Fin.append t.2.2.1 t.2.2.2)))
      else fun _ => false
    obtain ⟨τ, sub, hsub_mono, hτ⟩ := ramsey_subseq col
    -- Separate `ψ.body.atoms` into pure LIA and pure LRA formulas enforcing exact truth table `τ`
    let liaForm : BoolFormula LIAModAtom :=
      BoolFormula.conjList ((List.finRange ψ.body.atoms.length).filterMap fun k =>
        match ψ.body.atoms[k.val]'k.isLt with
        | .lia atom =>
          let f := BoolFormula.atom (LIAModAtom.ofLinAtom atom)
          some (if τ k then f else .not f)
        | .lra _ => none)
    let lraForm : BoolFormula LinAtom :=
      BoolFormula.conjList ((List.finRange ψ.body.atoms.length).filterMap fun k =>
        match ψ.body.atoms[k.val]'k.isLt with
        | .lia _ => none
        | .lra atom =>
          let f := BoolFormula.atom atom
          some (if τ k then f else .not f))
    have hsep_implies_ψ : ∀ (valI : ℕ → ℤ) (valR : ℕ → K),
        liaForm.eval (LIAModAtom.eval valI) →
        lraForm.eval (LinAtom.eval valR) →
        ψ.body.eval (DecompAtom.eval valI valR) := by
      intro valI valR hlia hlra
      have h01 : sub 0 < sub 1 := hsub_mono (by omega : (0 : ℕ) < 1)
      have hsat01 := hwit_spec h01
      refine (BoolFormula.eval_congr_atoms fun da hda => ?_).mpr hsat01
      rw [List.mem_iff_getElem] at hda
      obtain ⟨idx, hidx, rfl⟩ := hda
      let k : Fin ψ.body.atoms.length := ⟨idx, hidx⟩
      have hτk := congrFun (hτ (by omega : (0 : ℕ) < 1)) k
      simp only [col, h01, ↓reduceDIte] at hτk
      simp only [liaForm, lraForm, BoolFormula.eval_conjList, List.mem_filterMap,
        List.mem_finRange, true_and] at hlia hlra
      cases hget : ψ.body.atoms[idx] with
      | lia atom =>
        have hmem := hlia (if τ k then .atom (.ofLinAtom atom) else .not (.atom (.ofLinAtom atom)))
          ⟨k, by simp [k, hget]⟩
        simp only [k, hget, DecompAtom.eval_lia] at hτk
        cases htk : τ k
        · rw [htk] at hτk hmem
          simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
            BoolFormula.eval_not,             LIAModAtom.eval_ofLinAtom] at hmem
          rw [decide_eq_false_iff_not] at hτk
          simp only [DecompAtom.eval_lia]
          exact ⟨fun h => False.elim (hmem h), fun h => False.elim (hτk h)⟩
        · rw [htk] at hτk hmem
          simp only [↓reduceIte, BoolFormula.eval_atom,
            LIAModAtom.eval_ofLinAtom] at hmem
          rw [decide_eq_true_eq] at hτk
          simp only [DecompAtom.eval_lia]
          exact ⟨fun _ => hτk, fun _ => hmem⟩
      | lra atom =>
        have hmem := hlra (if τ k then .atom atom else .not (.atom atom)) ⟨k, by simp [k, hget]⟩
        simp only [k, hget, DecompAtom.eval_lra] at hτk
        cases htk : τ k
        · rw [htk] at hτk hmem
          simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
            BoolFormula.eval_not,               ] at hmem
          rw [decide_eq_false_iff_not] at hτk
          simp only [DecompAtom.eval_lra]
          exact ⟨fun h => False.elim (hmem h), fun h => False.elim (hτk h)⟩
        · rw [htk] at hτk hmem
          simp only [↓reduceIte, BoolFormula.eval_atom,             ] at hmem
          rw [decide_eq_true_eq] at hτk
          simp only [DecompAtom.eval_lra]
          exact ⟨fun _ => hτk, fun _ => hmem⟩
    -- Step 2: Build product clique on `(xI, xR)` and split via `hasInfiniteClique_prod_iff`
    let RInt : (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun xI yI =>
      ∃ w : Fin (n + bI) → ℤ, liaForm.eval (LIAModAtom.eval (extend4 xI yI zI w))
    let RReal : (Fin d → K) → (Fin d → K) → Prop := fun xR yR =>
      ∃ w : Fin (n + bR) → K, lraForm.eval (LinAtom.eval (extend4 xR yR zR w))
    have hprod_cl : HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin d → K) =>
        RInt p.1 q.1 ∧ RReal p.2 q.2) := by
      refine ⟨fun i => (fun l => ⌊(a (sub i)).1 l⌋,
          fun l => (a (sub i)).1 l - (⌊(a (sub i)).1 l⌋ : K)), ?_, fun i j hij => ?_⟩
      · intro i j heq
        have h1 : (fun l => ⌊(a (sub i)).1 l⌋) = (fun l => ⌊(a (sub j)).1 l⌋) :=
          congrArg Prod.fst heq
        have h2 : (fun l => (a (sub i)).1 l - (⌊(a (sub i)).1 l⌋ : K)) =
            (fun l => (a (sub j)).1 l - (⌊(a (sub j)).1 l⌋ : K)) := congrArg Prod.snd heq
        have haeq : a (sub i) = a (sub j) := by
          apply Subtype.ext
          funext l
          have h1l := congrFun h1 l
          have h2l := congrFun h2 l
          rw [h1l] at h2l
          linarith
        exact hsub_mono.injective (ha_inj haeq)
      · have hij' : sub i < sub j := hsub_mono hij
        set t := witEdge (sub i) (sub j) hij'
        refine ⟨⟨Fin.append t.1 t.2.1, ?_⟩, ⟨Fin.append t.2.2.1 t.2.2.2, ?_⟩⟩
        · simp only [liaForm, BoolFormula.eval_conjList, List.mem_filterMap, List.mem_finRange,
            true_and]
          rintro _ ⟨k, hsome⟩
          have hτk := congrFun (hτ hij) k
          simp only [col, hij', ↓reduceDIte] at hτk
          cases hget : ψ.body.atoms[k.val]'k.isLt with
          | lia atom =>
            simp only [hget, Option.some.injEq] at hsome
            subst hsome
            cases htk : τ k
            · rw [htk] at hτk
              rw [decide_eq_false_iff_not] at hτk
              simpa [LIAModAtom.eval_ofLinAtom, hget, t] using
                hτk
            · rw [htk] at hτk
              rw [decide_eq_true_eq] at hτk
              simpa [LIAModAtom.eval_ofLinAtom, hget, t] using
                hτk
          | lra _ => simp [hget] at hsome
        · simp only [lraForm, BoolFormula.eval_conjList, List.mem_filterMap, List.mem_finRange,
            true_and]
          rintro _ ⟨k, hsome⟩
          have hτk := congrFun (hτ hij) k
          simp only [col, hij', ↓reduceDIte] at hτk
          cases hget : ψ.body.atoms[k.val]'k.isLt with
          | lia _ => simp [hget] at hsome
          | lra atom =>
            simp only [hget, Option.some.injEq] at hsome
            subst hsome
            cases htk : τ k
            · rw [htk] at hτk
              rw [decide_eq_false_iff_not] at hτk
              simpa [hget, t] using hτk
            · rw [htk] at hτk
              rw [decide_eq_true_eq] at hτk
              simpa [hget, t] using hτk
    -- Helper to assemble the final LIRA clique from separate integer & real split sequences
    have hassemble : ∀ (xI : ℕ → Fin d → ℤ) (v1I v2I : ℕ → Fin (n + bI) → ℤ)
        (xR : ℕ → Fin d → K) (v1R v2R : ℕ → Fin (n + bR) → K),
        (∀ ⦃i j : ℕ⦄, i < j → (xI i ≠ xI j ∨ xR i ≠ xR j) ∧
          liaForm.eval (LIAModAtom.eval (extend4 (xI i) (xI j) zI (v1I i + v2I j))) ∧
          lraForm.eval (LinAtom.eval (extend4 (xR i) (xR j) zR (v1R i + v2R j)))) →
        HasInfiniteClique (fun p q :
            {v : Fin d → K // RespectsSorts inp.dimSorts v} ×
            {v : Fin n → K // RespectsSorts inp.boundSorts v} ×
            {v : Fin n → K // RespectsSorts inp.boundSorts v} =>
          inp.body.eval (LIRAAtom.eval (extend4 p.1.1 q.1.1 z (p.2.1.1 + q.2.2.1))) ∧
            p.1 ≠ q.1) := by
      intro xI v1I v2I xR v1R v2R hedge
      have hdecomp_ij : ∀ ⦃i j : ℕ⦄, i < j →
          (∀ l : Fin d, 0 ≤ xR i l ∧ xR i l < 1) ∧
          (∀ l : Fin d, 0 ≤ xR j l ∧ xR j l < 1) ∧
          (∀ l : Fin n, 0 ≤ (v1R i + v2R j) (Fin.castAdd bR l) ∧
            (v1R i + v2R j) (Fin.castAdd bR l) < 1) ∧
          RespectsSorts inp.dimSorts (fun l => (xI i l : K) + xR i l) ∧
          RespectsSorts inp.dimSorts (fun l => (xI j l : K) + xR j l) ∧
          RespectsSorts inp.boundSorts
            (fun l => ((v1I i + v2I j) (Fin.castAdd bI l) : K) +
              (v1R i + v2R j) (Fin.castAdd bR l)) ∧
          inp.body.eval (LIRAAtom.eval
            (extend4 (fun l => (xI i l : K) + xR i l) (fun l => (xI j l : K) + xR j l) z
              (fun l => ((v1I i + v2I j) (Fin.castAdd bI l) : K) +
                (v1R i + v2R j) (Fin.castAdd bR l)))) := by
        intro i j hij
        obtain ⟨_, hI, hR⟩ := hedge hij
        have hψ_ij := hsep_implies_ψ _ _ hI hR
        have happI : Fin.append (fun l : Fin n => (v1I i + v2I j) (Fin.castAdd bI l))
            (fun l : Fin bI => (v1I i + v2I j) (Fin.natAdd n l)) = v1I i + v2I j := by
          funext r
          refine Fin.addCases (fun l => by simp) (fun l => by simp) r
        have happR : Fin.append (fun l : Fin n => (v1R i + v2R j) (Fin.castAdd bR l))
            (fun l : Fin bR => (v1R i + v2R j) (Fin.natAdd n l)) = v1R i + v2R j := by
          funext r
          refine Fin.addCases (fun l => by simp) (fun l => by simp) r
        rw [← happI, ← happR] at hψ_ij
        exact hdecomp_sat _ _ _ _ _ _ _ _ hψ_ij
      have hx_sort : ∀ k : ℕ, RespectsSorts inp.dimSorts (fun l => (xI k l : K) + xR k l) :=
        fun k => (hdecomp_ij (by omega : k < k + 1)).2.2.2.1
      have hx_fr : ∀ k : ℕ, ∀ l : Fin d, 0 ≤ xR k l ∧ xR k l < 1 :=
        fun k => (hdecomp_ij (by omega : k < k + 1)).1
      let v1K : ℕ → Fin n → K := fun k l =>
        (v1I k (Fin.castAdd bI l) : K) +
          if inp.boundSorts[l.val] = true then 0 else v1R k (Fin.castAdd bR l)
      let v2K : ℕ → Fin n → K := fun k l =>
        (v2I k (Fin.castAdd bI l) : K) +
          if inp.boundSorts[l.val] = true then 0 else v2R k (Fin.castAdd bR l)
      have hv1_sort : ∀ k : ℕ, RespectsSorts inp.boundSorts (v1K k) := by
        intro k l hl; simp [v1K, hl]
      have hv2_sort : ∀ k : ℕ, RespectsSorts inp.boundSorts (v2K k) := by
        intro k l hl; simp [v2K, hl]
      let pt : ℕ → {v : Fin d → K // RespectsSorts inp.dimSorts v} ×
          {v : Fin n → K // RespectsSorts inp.boundSorts v} ×
          {v : Fin n → K // RespectsSorts inp.boundSorts v} := fun k =>
        (⟨fun l => (xI k l : K) + xR k l, hx_sort k⟩,
         ⟨v1K k, hv1_sort k⟩,
         ⟨v2K k, hv2_sort k⟩)
      have hne_pt : ∀ ⦃i j : ℕ⦄, i < j → (pt i).1 ≠ (pt j).1 := by
        intro i j hij heq
        have hval := congrArg Subtype.val heq
        have hpair : xI i = xI j ∧ xR i = xR j := by
          constructor <;> funext l
          · exact (intCast_add_frac_injective (hx_fr i l) (hx_fr j l) (congrFun hval l)).1
          · exact (intCast_add_frac_injective (hx_fr i l) (hx_fr j l) (congrFun hval l)).2
        rcases (hedge hij).1 with hneI | hneR
        · exact hneI hpair.1
        · exact hneR hpair.2
      refine ⟨pt, ?_, fun i j hij => ?_⟩
      · intro i j heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hne_pt hlt (congrArg Prod.fst heq)
        · exact hne_pt hgt (congrArg Prod.fst heq).symm
      · refine ⟨?_, hne_pt hij⟩
        have hdec := hdecomp_ij hij
        have hv_eq : v1K i + v2K j =
            fun l => ((v1I i + v2I j) (Fin.castAdd bI l) : K) +
              (v1R i + v2R j) (Fin.castAdd bR l) := by
          funext l
          simp only [Pi.add_apply, v1K, v2K, Int.cast_add]
          by_cases hs : inp.boundSorts[l.val] = true
          · simp only [hs, ↓reduceIte, add_zero]
            -- Since `boundSorts[l] = true`, fractional part `(v1R i + v2R j) l` equals `0`
            have hsw := hdec.2.2.2.2.2.1 l hs
            have hfr := hdec.2.2.1 l
            dsimp only at hsw
            rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hfr, add_zero] at hsw
            simp only [Pi.add_apply, Int.cast_add] at hsw
            linarith
          · simp only [eq_false hs, ↓reduceIte]
            ring
        simpa only [pt, hv_eq] using hdec.2.2.2.2.2.2
    -- Step 3: Split via `hasInfiniteClique_prod_iff` into the 3 cases
    rcases (hasInfiniteClique_prod_iff RInt RReal).mp hprod_cl with
      ⟨hclI, hclR⟩ | ⟨hclI, ⟨xR₀, ⟨wR₀, hwR₀⟩⟩⟩ | ⟨⟨xI₀, ⟨wI₀, hwI₀⟩⟩, hclR⟩
    · -- Case A: Both integer and real parts vary infinitely
      obtain ⟨seqI, _, hseqI⟩ :=
        (ramsey_exists_presburger (d := d) (m := m) (n := n + bI) (.qf liaForm) zI).mp hclI
      obtain ⟨seqR, _, hseqR⟩ :=
        (ramsey_exists_real (K := K) (d := d) (m := m) (n := n + bR) (.qf lraForm) zR).mp hclR
      exact hassemble (fun i => (seqI i).1) (fun i => (seqI i).2.1) (fun i => (seqI i).2.2)
        (fun i => (seqR i).1) (fun i => (seqR i).2.1) (fun i => (seqR i).2.2)
        (fun _ _ hij => ⟨Or.inl (hseqI hij).2, (hseqI hij).1, (hseqR hij).1⟩)
    · -- Case B: Integer part varies infinitely, real part constant
      obtain ⟨seqI, _, hseqI⟩ :=
        (ramsey_exists_presburger (d := d) (m := m) (n := n + bI) (.qf liaForm) zI).mp hclI
      exact hassemble (fun i => (seqI i).1) (fun i => (seqI i).2.1) (fun i => (seqI i).2.2)
        (fun _ => xR₀) (fun _ => wR₀) (fun _ => 0)
        (fun _ _ hij => ⟨Or.inl (hseqI hij).2, (hseqI hij).1, by simpa using hwR₀⟩)
    · -- Case C: Real part varies infinitely, integer part constant
      obtain ⟨seqR, _, hseqR⟩ :=
        (ramsey_exists_real (K := K) (d := d) (m := m) (n := n + bR) (.qf lraForm) zR).mp hclR
      exact hassemble (fun _ => xI₀) (fun _ => wI₀) (fun _ => 0)
        (fun i => (seqR i).1) (fun i => (seqR i).2.1) (fun i => (seqR i).2.2)
        (fun _ _ hij => ⟨Or.inr (hseqR hij).2, by simpa using hwI₀, (hseqR hij).1⟩)
  · rintro ⟨hz_sort, ⟨seq, _, hseq_edge⟩⟩
    refine ⟨hz_sort, fun i => (seq i).1, ?_, fun i j hij => ?_⟩
    · intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm
    · exact ⟨(seq i).2.1.1 + (seq j).2.2.1,
        respectsSorts_add (seq i).2.1.2 (seq j).2.2.2, (hseq_edge hij).1⟩

end Papers.arxiv_2311_04031
