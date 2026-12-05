module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.BoundedBanachReversal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hirst's Second-Order Countable Banach Equivalences and Model Witnesses

This module completes the formalization of Section 1 of Jeffry L. Hirst and Carl Mummert,
*Banach's theorem in higher order reverse mathematics* (`main.tex`,
`arXiv:2303.05355v1`), establishing:

1. **Reversal and equivalence for Bounded Countable Banach's Theorem**:
   `modelsWKL0_of_modelsBoundedCountableBanach` and `modelsWKL0_iff_modelsBoundedCountableBanach`
   ($\mathsf{WKL}_0 \leftrightarrow \text{Bounded Countable Banach}$ over $\mathsf{RCA}_0$).
2. **Equivalence for Countable Banach's Theorem**: `modelsCountableBanach_of_modelsACA0`,
   `modelsACA0_of_modelsCountableBanach`, and `modelsACA0_iff_modelsCountableBanach`
   ($\mathsf{ACA}_0 \leftrightarrow \text{Countable Banach}$ over $\mathsf{RCA}_0$).
3. **Model witnesses**: positive witnesses on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ and
   negative witnesses on the computable $\omega$-model $\mathsf{REC}$ (`computableOmegaModel`).

## Main declarations

- `b10_odd_case`: internal $\mathsf{I}\Sigma^0_0$ branch-forcing lemma for odd least witnesses in
  the $B_{10}$ strip construction.
- `modelsWKL0_of_modelsBoundedCountableBanach`, `modelsWKL0_iff_modelsBoundedCountableBanach`:
  reversal from `ModelsBoundedCountableBanach` to $\mathsf{WKL}_0$ and full equivalence over
  $\mathsf{RCA}_0$.
- `modelsCountableBanach_of_modelsACA0`, `modelsACA0_of_modelsCountableBanach`,
  `modelsACA0_iff_modelsCountableBanach`: equivalence of $\mathsf{ACA}_0$ and
  `ModelsCountableBanach` over $\mathsf{RCA}_0$.
- `modelsCountableBanach_nat_univ`, `not_modelsCountableBanach_computableOmegaModel`,
  `modelsBoundedCountableBanach_nat_univ`,
  `not_modelsBoundedCountableBanach_computableOmegaModel`: standard and computable $\omega$-model
  witnesses.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 1 & Section 4):
  - `Theorem \ref{t:hirst1}` (lines 130–136): `modelsCountableBanach_of_modelsACA0`,
    `modelsACA0_of_modelsCountableBanach`, `modelsACA0_iff_modelsCountableBanach`.
  - `Theorem \ref{t:hirst2}` (lines 138–145): `modelsWKL0_of_modelsBoundedCountableBanach`,
    `modelsWKL0_iff_modelsBoundedCountableBanach`.
  - `Proposition \ref{B10}` (lines 802–988): `b10_odd_case` and parallel $B_{10}$ separation inside
    `modelsWKL0_of_modelsBoundedCountableBanach`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

section Helpers

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩
private theorem eval_fv {M : Type*} [ExpArith M] {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ := by
  have heq : (⟨i, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl; rw [heq, Fin.snoc_castSucc]

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := by
  have heq : (⟨m, h⟩ : Fin (m + 1)) = Fin.last m := rfl; rw [heq, Fin.snoc_last]

private def twoT {n : ℕ} : L2Term n := .add .one .one
private def threeT {n : ℕ} : L2Term n := .add twoT .one
private theorem eval_twoT {M : Type*} [ExpArith M] {n : ℕ} (v : Fin n → M) :
    twoT.eval v = 2 := by simp only [twoT, L2Term.eval_add, L2Term.eval_one, one_add_one_eq_two]
private theorem eval_threeT {M : Type*} [ExpArith M] {n : ℕ} (v : Fin n → M) :
    threeT.eval v = 3 := by
  simp only [threeT, L2Term.eval_add, L2Term.eval_one, eval_twoT]
  have h : (2 : M) + 1 = 3 := by norm_num
  exact h

private def mPairBoundT {n : ℕ} (tx ty : L2Term n) : L2Term n :=
  .add (.mul (.add tx ty) (.add (.add tx ty) .one)) (.mul twoT ty)

private theorem mPair_le_mPairBoundT {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {n : ℕ} (tx ty : L2Term n) (v : Fin n → M) :
    ExpArith.mPair (tx.eval v) (ty.eval v) ≤ (mPairBoundT tx ty).eval v := by
  have heq : (mPairBoundT tx ty).eval v = 2 * ExpArith.mPair (tx.eval v) (ty.eval v) := by
    simp only [mPairBoundT, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, eval_twoT]
    exact (ExpArith.mPair_eq_iff hI0).mp rfl
  rw [heq, two_mul]; exact le_self_add

private theorem le_two_mul {M : Type*} [ExpArith M] (a : M) : a ≤ 2 * a := by
  rw [two_mul]; exact le_self_add

private theorem mPair_mono_right {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (x : M) {y₁ y₂ : M} (hy : y₁ ≤ y₂) :
    ExpArith.mPair x y₁ ≤ ExpArith.mPair x y₂ := by
  by_contra hlt; push Not at hlt
  have h2lt : 2 * ExpArith.mPair x y₂ < 2 * ExpArith.mPair x y₁ :=
    mul_lt_mul_of_pos_left hlt ExpArith.two_pos
  have h1 : (x + y₁) * (x + y₁ + 1) + 2 * y₁ = 2 * ExpArith.mPair x y₁ :=
    (ExpArith.mPair_eq_iff hI0).mp rfl
  have h2 : (x + y₂) * (x + y₂ + 1) + 2 * y₂ = 2 * ExpArith.mPair x y₂ :=
    (ExpArith.mPair_eq_iff hI0).mp rfl
  rw [← h1, ← h2] at h2lt
  have hsum : x + y₁ ≤ x + y₂ := add_le_add_right hy x
  exact not_lt_of_ge (add_le_add (mul_le_mul hsum (add_le_add_left hsum 1) zero_le zero_le)
    (mul_le_mul_of_nonneg_left hy zero_le)) h2lt

private theorem mPair_graph_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f : M → M) (x y : M) :
    ExpArith.mPair x y ∈ {p : M | ∃ a : M, p = ExpArith.mPair a (f a)} ↔ f x = y := by
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 ha; rfl,
    fun h ↦ ⟨x, by rw [h]⟩⟩

private theorem mUnpair1_le' {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (p : M) : ExpArith.mUnpair1 p ≤ p :=
  (ExpArith.le_mPair_left hI0 _ _).trans_eq (ExpArith.mPair_mUnpair hI0 p)

private theorem mUnpair2_le' {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (p : M) : ExpArith.mUnpair2 p ≤ p :=
  (ExpArith.le_mPair_right hI0 _ _).trans_eq (ExpArith.mPair_mUnpair hI0 p)

end Helpers

section BoundedBanachToWKL0

/-- Odd-witness branch forcing for the $B_{10}$ strip construction: if $2 k + 1$ is the least
witness of $Q$, then any coded Banach bijection $h$ satisfies
$h(\langle x, 1 \rangle) \ne \langle x, 0 \rangle$. -/
theorem b10_odd_case {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {Q : M → Prop}
    (hQ : ∀ n : M, (∃ t : M, t + 2 ≤ n ∧ Q t) → ∃ s : M, IsLeastUnder Q n s)
    {f₀ f₁ h : M → M} {x k : M} (hs : Q (2 * k + 1)) (hmin : ∀ t < 2 * k + 1, ¬ Q t)
    (hf₀_fst : ∀ p, ExpArith.mUnpair1 (f₀ p) = ExpArith.mUnpair1 p)
    (hf₀ : ∀ p, ExpArith.mUnpair1 p = x →
      f₀ p = ExpArith.mPair x (b10F0 Q (ExpArith.mUnpair2 p)))
    (hf₁ : ∀ p, ExpArith.mUnpair1 p = x →
      f₁ p = ExpArith.mPair x (b10F1 Q (ExpArith.mUnpair2 p)))
    (hh_surj : Function.Surjective h) (hh_prop : ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m)
    {Gh : Set M} (hGh : Gh = {p : M | ∃ a : M, p = ExpArith.mPair a (h a)}) (hGh_mem : Gh ∈ 𝒮) :
    h (ExpArith.mPair x 1) ≠ ExpArith.mPair x 0 := by
  have hlt_2k1 : ∀ {i : M}, i < k → ∀ t : M, t + 2 ≤ 2 * i + 3 → t < 2 * k + 1 := by
    intro i hik t htn
    have hik1 : i + 1 ≤ k := ExpArith.add_one_le_iff.mpr hik
    have ht1 : t + 2 ≤ 2 * k + 1 := calc
      t + 2 ≤ 2 * i + 3 := htn
      _ = 2 * (i + 1) + 1 := by rw [two_mul_add_three_eq]; ring
      _ ≤ 2 * k + 1 := add_le_add (mul_le_mul_of_nonneg_left hik1 zero_le) le_rfl
    by_contra hge
    have h1 : (2 * k + 1) + 2 ≤ t + 2 := add_le_add (not_lt.mp hge) le_rfl
    exact not_lt_of_ge h1 (lt_of_le_of_lt ht1 (lt_add_of_pos_right _ ExpArith.two_pos))
  have hnot_r0 : ∀ b, f₀ b ≠ ExpArith.mPair x (2 * k + 3) := fun b hb ↦ by
    have hbx : ExpArith.mUnpair1 b = x := by
      have h1 := congrArg ExpArith.mUnpair1 hb
      rwa [hf₀_fst b, ExpArith.mUnpair1_mPair hI0] at h1
    rw [hf₀ b hbx] at hb
    obtain ⟨_, hfb⟩ := ExpArith.mPair_injective hI0 hb
    set n := ExpArith.mUnpair2 b
    have h2k3 : IsOddGe3M (2 * k + 3) := (isOddGe3M_iff _).mpr ⟨k, rfl⟩
    rcases even_or_odd_of_isigma0 hI0 n with he | ho
    · have hfn : b10F0 Q n = n + 2 := by
        rcases (b10F0_rel_iff hI0 hQ n (b10F0 Q n)).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (isEvenM_ne_one he h).elim
        · exact (isEvenM_not_isOddGe3M he h).elim
      obtain ⟨j, hj⟩ := (isEvenM_iff n).mp he
      exact isEvenM_not_isOddGe3M ((isEvenM_iff _).mpr ⟨j + 1, by rw [← hfb, hfn, ← hj]; ring⟩) h2k3
    · rcases odd_cases_of_isigma0 ho with h1 | hod
      · have hfn : b10F0 Q n = 0 := by
          rcases (b10F0_rel_iff hI0 hQ n (b10F0 Q n)).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact (isEvenM_ne_one h h1).elim
          · exact h
          · exact (isOddGe3M_ne_one h h1).elim
        rw [hfn, two_mul_add_three_eq] at hfb
        exact (add_pos_of_nonneg_of_pos zero_le ExpArith.two_pos).ne hfb
      · rcases (b10F0_rel_iff hI0 hQ n (b10F0 Q n)).mp rfl with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨hno, hz⟩ | ⟨s, hs', hc⟩⟩
        · exact (isEvenM_not_isOddGe3M h hod).elim
        · exact (isOddGe3M_ne_one hod h).elim
        · rw [hfb] at hz
          have hle : (2 * k + 1) + 2 ≤ n :=
            le_trans (add_le_add (by rw [two_mul_add_three_eq]; exact le_self_add) le_rfl) hz.le
          exact hno (2 * k + 1) hle hs
        · rcases hc with ⟨hse, ⟨_, hz⟩ | ⟨_, heq⟩⟩ | ⟨_, ⟨hs2_eq, hz⟩ | ⟨hs2, heq⟩⟩
          · rw [hfb] at hz
            have hle : (2 * k + 1) + 2 ≤ n :=
              le_trans (add_le_add (by rw [two_mul_add_three_eq]; exact le_self_add) le_rfl) hz.le
            have hs_eq : s = 2 * k + 1 :=
              isLeastUnder_unique hs' (isLeastUnder_iff.mpr ⟨hle, hs, hmin⟩)
            obtain ⟨j, hj⟩ := (isEvenM_iff s).mp hse
            exact two_mul_ne_two_mul_add_one j k (hj.trans hs_eq)
          · rw [heq] at hfb
            have hs_eq : s = 2 * k + 1 := isLeastUnder_unique hs'
              (isLeastUnder_iff.mpr ⟨by rw [hfb, two_mul_add_three_eq], hs, hmin⟩)
            obtain ⟨j, hj⟩ := (isEvenM_iff s).mp hse
            exact two_mul_ne_two_mul_add_one j k (hj.trans hs_eq)
          · rw [hfb] at hz
            have hlt : 2 * k + 3 < n := hz ▸ lt_add_of_pos_right _ ExpArith.two_pos
            have hle : (2 * k + 1) + 2 ≤ n :=
              le_trans (add_le_add (by rw [two_mul_add_three_eq]; exact le_self_add) le_rfl) hz.le
            have hs_eq : s = 2 * k + 1 :=
              isLeastUnder_unique hs' (isLeastUnder_iff.mpr ⟨hle, hs, hmin⟩)
            exact absurd (hs_eq ▸ hs2_eq)
              (ne_of_lt (by rw [← two_mul_add_three_eq]; exact hlt))
          · rw [heq] at hfb
            have hs_eq : s = 2 * k + 1 := isLeastUnder_unique hs'
              (isLeastUnder_iff.mpr ⟨by rw [hfb, two_mul_add_three_eq], hs, hmin⟩)
            exact hs2 (by rw [hs_eq, ← two_mul_add_three_eq, ← hfb])
  have hbase_step : h (ExpArith.mPair x (2 * k + 3)) = ExpArith.mPair x (2 * k + 3) := by
    obtain ⟨m, hm⟩ := hh_surj (ExpArith.mPair x (2 * k + 3))
    rcases hh_prop m (ExpArith.mPair x (2 * k + 3)) hm with h0 | h1
    · exact (hnot_r0 m h0).elim
    · have hf1_eq : f₁ (ExpArith.mPair x (2 * k + 3)) = ExpArith.mPair x (2 * k + 3) := by
        rw [hf₁ _ (ExpArith.mUnpair1_mPair hI0 _ _), ExpArith.mUnpair2_mPair hI0]
        congr 1
        refine (b10F1_rel_iff hI0 hQ (2 * k + 3) (2 * k + 3)).mpr (Or.inr (Or.inr
          ⟨(isOddGe3M_iff _).mpr ⟨k, rfl⟩, Or.inr ⟨2 * k + 1,
            isLeastUnder_iff.mpr ⟨by rw [two_mul_add_three_eq], hs, hmin⟩, Or.inr ⟨fun he ↦
              let ⟨j, hj⟩ := (isEvenM_iff _).mp he
              two_mul_ne_two_mul_add_one j k hj, Or.inl ⟨(two_mul_add_three_eq k).symm, rfl⟩⟩⟩⟩))
      have hm_eq : m = ExpArith.mPair x (2 * k + 3) := h1.symm.trans hf1_eq
      rw [hm_eq] at hm; exact hm
  let indF : L2Formula 3 1 := .imp (.le (fv 2) (fv 1))
    (L2Formula.bdExLe (fv 1) (.and (.eq (.add (fv 3) (fv 2)) (fv 1))
      (L2Formula.bdExLe (mPairBoundT (fv 0) (.add (.mul twoT (fv 3)) threeT))
        (.and (ExpArith.mPairEqFormula (fv 0) (.add (.mul twoT (fv 3)) threeT) (fv 4))
          (ExpArith.mPairMemFormula 0 (fv 4) (fv 4))))))
  have hindF : indF.IsSigma0 := .imp (.le _ _) (.bdExLe _ (.and (.eq _ _) (.bdExLe _
    (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _)))))
  let v0 : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 x) k
  have hev : ∀ d : M, indF.Holds (Fin.snoc v0 d) ![Gh] ↔
      (d ≤ k → ∃ i ≤ k, i + d = k ∧
        h (ExpArith.mPair x (2 * i + 3)) = ExpArith.mPair x (2 * i + 3)) := fun d ↦ by
    simp only [indF, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLe,
      L2Formula.holds_and, L2Formula.holds_eq, ExpArith.holds_mPairEqFormula_iff hI0,
      ExpArith.holds_mPairMemFormula_iff hI0, L2Term.eval_add, L2Term.eval_mul, eval_twoT,
      eval_threeT, eval_fv, v0, Matrix.cons_val_zero, hGh, mPair_graph_iff hI0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun ⟨_, _, hp1, hh⟩ ↦ by rw [← hp1] at hh; exact hh, fun hh ↦ ?_⟩
    have hbd1 : ExpArith.mPair x (2 * i + 3) ≤
        (mPairBoundT (fv 0) (.add (.mul twoT (fv 3)) threeT)).eval
          (Fin.snoc (Fin.snoc v0 d) i) := by
      have hm := mPair_le_mPairBoundT hI0 (fv 0) (.add (.mul twoT (fv 3)) threeT)
        (Fin.snoc (Fin.snoc v0 d) i)
      simp only [L2Term.eval_add, L2Term.eval_mul, eval_fv, eval_twoT, eval_threeT, v0] at hm
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last] at hm
      exact hm
    exact ⟨ExpArith.mPair x (2 * i + 3), hbd1, rfl, hh⟩
  have hstep : ∀ d : M, indF.Holds (Fin.snoc v0 d) ![Gh] →
      indF.Holds (Fin.snoc v0 (d + 1)) ![Gh] := fun d hd ↦ (hev (d + 1)).mpr fun hd1 ↦ by
    obtain ⟨i, hik, hid, hhi⟩ := (hev d).mp hd (le_trans (le_of_lt (ExpArith.lt_add_one d)) hd1)
    have hipos : 0 < i := by
      by_contra hle; obtain rfl : i = 0 := le_antisymm (not_lt.mp hle) zero_le
      rw [zero_add] at hid; exact not_lt_of_ge (hid ▸ hd1) (ExpArith.lt_add_one d)
    obtain ⟨i', hi'⟩ := exists_add_of_le
      (show (1 : M) ≤ i by simpa using ExpArith.add_one_le_iff.mpr hipos)
    have hi'eq : i = i' + 1 := by rw [hi', add_comm]
    have hi'lt : i' < k := lt_of_lt_of_le (hi'eq ▸ ExpArith.lt_add_one i') hik
    have h2i1 : 2 * i + 1 = 2 * i' + 3 := by rw [hi'eq, two_mul_add_three_eq]; ring
    have hno : ∀ t : M, t + 2 ≤ 2 * i' + 3 → ¬ Q t := fun t ht ↦ hmin t (hlt_2k1 hi'lt t ht)
    obtain ⟨m, hm⟩ := hh_surj (ExpArith.mPair x (2 * i + 1))
    have hnot_f0 : f₀ m ≠ ExpArith.mPair x (2 * i + 1) := by
      intro hf0_eq
      have hx' : ExpArith.mUnpair1 m = x := by
        have h1 := congrArg ExpArith.mUnpair1 hf0_eq
        rwa [hf₀_fst m, ExpArith.mUnpair1_mPair hI0] at h1
      rw [hf₀ m hx'] at hf0_eq
      obtain ⟨_, hn'⟩ := ExpArith.mPair_injective hI0 hf0_eq
      set n' := ExpArith.mUnpair2 m
      have h2i3 : IsOddGe3M (2 * i' + 3) := (isOddGe3M_iff _).mpr ⟨i', rfl⟩
      rcases even_or_odd_of_isigma0 hI0 n' with he | ho
      · have hfn' : b10F0 Q n' = n' + 2 := by
          rcases (b10F0_rel_iff hI0 hQ n' (b10F0 Q n')).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact (isEvenM_ne_one he h).elim
          · exact (isEvenM_not_isOddGe3M he h).elim
        obtain ⟨j, hj⟩ := (isEvenM_iff n').mp he
        exact isEvenM_not_isOddGe3M ((isEvenM_iff _).mpr ⟨j + 1,
          by rw [← h2i1, ← hn', hfn', ← hj]; ring⟩) h2i3
      · rcases odd_cases_of_isigma0 ho with h1 | hod
        · have hfn' : b10F0 Q n' = 0 := by
            rcases (b10F0_rel_iff hI0 hQ n' (b10F0 Q n')).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · exact (isEvenM_ne_one h h1).elim
            · exact h
            · exact (isOddGe3M_ne_one h h1).elim
          exact two_mul_add_three_ne_one i' (by
            exfalso; have h0 := hn'.symm.trans hfn'; rw [h2i1, two_mul_add_three_eq] at h0
            exact (add_pos_of_nonneg_of_pos zero_le ExpArith.two_pos).ne' h0)
        · rcases (b10F0_rel_iff hI0 hQ n' (b10F0 Q n')).mp rfl with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, hz⟩ | ⟨s, hs', hc⟩⟩
          · exact (isEvenM_not_isOddGe3M h hod).elim
          · exact (isOddGe3M_ne_one hod h).elim
          · have hn'eq : n' = 2 * i + 3 := by
              rw [← hz, hn', ← two_mul_add_three_eq]
            have hm_eq : m = ExpArith.mPair x (2 * i + 3) := by
              rw [← ExpArith.mPair_mUnpair hI0 m, hx',
                show ExpArith.mUnpair2 m = 2 * i + 3 from hn'eq]
            rw [hm_eq, hhi] at hm
            have h31 := (ExpArith.mPair_injective hI0 hm).2
            rw [two_mul_add_three_eq] at h31
            have h02 : 2 * i + 1 + 0 = 2 * i + 1 + 2 := by simpa using h31.symm
            exact ExpArith.two_pos.ne (ExpArith.add_left_cancel' h02)
          · have hdisj : b10F0 Q n' = n' ∨ b10F0 Q n' + 2 = n' := by
              rcases hc with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> simp [h]
            rcases hdisj with heq | heq
            · have hn'eq : n' = 2 * i' + 3 := heq.symm.trans (hn'.trans h2i1)
              have hs1 := (isLeastUnder_iff.mp hs').1
              have hs2 := (isLeastUnder_iff.mp hs').2.1
              exact hno s (hn'eq ▸ hs1) hs2
            · have hn'eq : n' = 2 * i + 3 := by
                rw [← heq, hn', ← two_mul_add_three_eq]
              have hm_eq : m = ExpArith.mPair x (2 * i + 3) := by
                rw [← ExpArith.mPair_mUnpair hI0 m, hx',
                  show ExpArith.mUnpair2 m = 2 * i + 3 from hn'eq]
              rw [hm_eq, hhi] at hm
              have h31 := (ExpArith.mPair_injective hI0 hm).2
              rw [two_mul_add_three_eq] at h31
              have h02 : 2 * i + 1 + 0 = 2 * i + 1 + 2 := by simpa using h31.symm
              exact ExpArith.two_pos.ne (ExpArith.add_left_cancel' h02)
    rcases hh_prop m (ExpArith.mPair x (2 * i + 1)) hm with h0 | h1
    · exact (hnot_f0 h0).elim
    · refine ⟨i', le_of_lt hi'lt, by rw [← hid, hi'eq]; ring, ?_⟩
      have hf1_eq : f₁ (ExpArith.mPair x (2 * i' + 3)) = ExpArith.mPair x (2 * i' + 3) := by
        rw [hf₁ _ (ExpArith.mUnpair1_mPair hI0 _ _), ExpArith.mUnpair2_mPair hI0]
        congr 1
        refine (b10F1_rel_iff hI0 hQ (2 * i' + 3) (2 * i' + 3)).mpr (Or.inr (Or.inr
          ⟨(isOddGe3M_iff _).mpr ⟨i', rfl⟩, Or.inl ⟨hno, rfl⟩⟩))
      have hm_eq : m = ExpArith.mPair x (2 * i' + 3) := by
        rw [h2i1] at h1; exact h1.symm.trans hf1_eq
      rw [hm_eq, h2i1] at hm; exact hm
  have h3_3 : h (ExpArith.mPair x 3) = ExpArith.mPair x 3 := by
    obtain ⟨i, _, hik, hhi⟩ := (hev k).mp (hI0 indF hindF v0 ![Gh]
      (fun j ↦ by fin_cases j; exact hGh_mem) ((hev 0).mpr fun _ ↦ ⟨k, le_rfl, add_zero k,
        hbase_step⟩) hstep k) le_rfl
    obtain rfl : i = 0 := ExpArith.add_right_cancel' (hik.trans (zero_add k).symm)
    simpa using hhi
  obtain ⟨m, hm⟩ := hh_surj (ExpArith.mPair x 1)
  have hnot_f0_1 : f₀ m ≠ ExpArith.mPair x 1 := by
    intro hf0_eq
    have hx' : ExpArith.mUnpair1 m = x := by
      have h1 := congrArg ExpArith.mUnpair1 hf0_eq
      rwa [hf₀_fst m, ExpArith.mUnpair1_mPair hI0] at h1
    rw [hf₀ m hx'] at hf0_eq
    obtain ⟨_, hn'⟩ := ExpArith.mPair_injective hI0 hf0_eq
    set n' := ExpArith.mUnpair2 m
    have hn'3 : n' = 3 := by
      rcases even_or_odd_of_isigma0 hI0 n' with he | ho
      · have hfn' : b10F0 Q n' = n' + 2 := by
          rcases (b10F0_rel_iff hI0 hQ n' (b10F0 Q n')).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact (isEvenM_ne_one he h).elim
          · exact (isEvenM_not_isOddGe3M he h).elim
        obtain ⟨j, hj⟩ := (isEvenM_iff n').mp he
        have hj1 : 2 * j + 2 = 1 := by rw [hj, ← hfn', hn']
        exact (two_mul_ne_two_mul_add_one (j + 1) 0 (calc
          2 * (j + 1) = 2 * j + 2 := by ring
          _ = 2 * 0 + 1 := by rw [hj1]; simp)).elim
      · rcases odd_cases_of_isigma0 ho with h1 | hod
        · have hfn' : b10F0 Q n' = 0 := by
            rcases (b10F0_rel_iff hI0 hQ n' (b10F0 Q n')).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · exact (isEvenM_ne_one h h1).elim
            · exact h
            · exact (isOddGe3M_ne_one h h1).elim
          exact (zero_ne_one (hfn'.symm.trans hn')).elim
        · rcases (b10F0_rel_iff hI0 hQ n' (b10F0 Q n')).mp rfl with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, hz⟩ | ⟨_, _, hc⟩⟩
          · exact (isEvenM_not_isOddGe3M h hod).elim
          · exact (isOddGe3M_ne_one hod h).elim
          · rw [← hz, hn']; have h12 : (1 : M) + 2 = 3 := by norm_num
            exact h12
          · have hdisj : b10F0 Q n' = n' ∨ b10F0 Q n' + 2 = n' := by
              rcases hc with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> simp [h]
            rcases hdisj with heq | heq
            · exact (isOddGe3M_ne_one hod (heq.symm.trans hn')).elim
            · rw [← heq, hn']; have h12 : (1 : M) + 2 = 3 := by norm_num
              exact h12
    have hm3 : m = ExpArith.mPair x 3 := by
      rw [← ExpArith.mPair_mUnpair hI0 m, hx', show ExpArith.mUnpair2 m = 3 from hn'3]
    rw [hm3, h3_3] at hm
    have h31 : (3 : M) = 1 := (ExpArith.mPair_injective hI0 hm).2
    exact two_mul_add_three_ne_one (0 : M) (by rw [mul_zero, zero_add]; exact h31)
  rcases hh_prop m (ExpArith.mPair x 1) hm with h0 | h1
  · exact (hnot_f0_1 h0).elim
  · have hf1_1 : f₁ (ExpArith.mPair x 1) = ExpArith.mPair x 1 := by
      rw [hf₁ _ (ExpArith.mUnpair1_mPair hI0 _ _), ExpArith.mUnpair2_mPair hI0]
      congr 1
      rcases (b10F1_rel_iff hI0 hQ 1 (b10F1 Q 1)).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact (isEvenM_ne_one h rfl).elim
      · exact h
      · exact (isOddGe3M_ne_one h rfl).elim
    have hm_eq : m = ExpArith.mPair x 1 := h1.symm.trans hf1_1
    rw [hm_eq] at hm
    intro h0
    exact zero_ne_one ((ExpArith.mPair_injective hI0 (h0.symm.trans hm)).2)

/-- Over $\mathsf{RCA}_0$, Bounded Countable Banach's Theorem implies $\mathsf{WKL}_0$. -/
theorem modelsWKL0_of_modelsBoundedCountableBanach {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) (hBCB : ModelsBoundedCountableBanach M 𝒮) : ModelsWKL0 M 𝒮 := by
  classical
  refine ModelsSigma1Sep.modelsWKL0 hRCA fun {m k} φ ψ hφ hψ v S hS hdisj ↦ ?_
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  obtain ⟨θ₁, hθ₁, hiff₁⟩ := exists_single_ex_of_isSigma1 hI0 hφ
  obtain ⟨θ₂, hθ₂, hiff₂⟩ := exists_single_ex_of_isSigma1 hI0 hψ
  let P := b10PredF θ₁ θ₂
  have hP : P.IsSigma0 := isSigma0_b10PredF hθ₁ hθ₂
  let Q : M → M → Prop := fun x t ↦ P.Holds (Fin.snoc (Fin.snoc v x) t) S
  have hQ_least : ∀ x n : M, (∃ t : M, t + 2 ≤ n ∧ Q x t) → ∃ s : M, IsLeastUnder (Q x) n s := by
    intro x n ⟨t, htn, hqt⟩
    obtain ⟨s, hqs, hmin⟩ := exists_least_sigma0 hI0 P hP (Fin.snoc v x) S hS ⟨t, hqt⟩
    have hst : s ≤ t := by by_contra hgt; exact hmin t (not_le.mp hgt) hqt
    exact ⟨s, isLeastUnder_iff.mpr ⟨le_trans (add_le_add hst le_rfl) htn, hqs, hmin⟩⟩
  let f₀ : M → M := fun p ↦
    ExpArith.mPair (ExpArith.mUnpair1 p) (b10F0 (Q (ExpArith.mUnpair1 p)) (ExpArith.mUnpair2 p))
  let f₁ : M → M := fun p ↦
    ExpArith.mPair (ExpArith.mUnpair1 p) (b10F1 (Q (ExpArith.mUnpair1 p)) (ExpArith.mUnpair2 p))
  let liftRelF (relF : L2Formula (m + 3) k) : L2Formula (m + 2) k :=
    L2Formula.bdExLe (fv m) (L2Formula.bdExLe (fv m) (L2Formula.bdExLe (fv (m + 1))
      (.and (ExpArith.mPairEqFormula (fv (m + 2)) (fv (m + 3)) (fv m))
        (.and (ExpArith.mPairEqFormula (fv (m + 2)) (fv (m + 4)) (fv (m + 1)))
          (relF.renameVars (Fin.snoc (Fin.snoc (Fin.snoc
            (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
            (Fin.last (m + 2)).castSucc.castSucc) (Fin.last (m + 3)).castSucc)
            (Fin.last (m + 4))))))))
  have lift_coded : ∀ (g : M → M → M) (F : M → M) (relF : L2Formula (m + 3) k), relF.IsSigma0 →
      (∀ p, F p = ExpArith.mPair (ExpArith.mUnpair1 p)
        (g (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p))) →
      (∀ x n z, relF.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) n) z) S ↔ g x n = z) →
      IsCodedFun M 𝒮 F := by
    intro g F relF hrel hF hg
    refine hRCA.1.isCodedFun_of_isSigma0 (liftRelF relF)
      (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (hrel.renameVars _))))))
      v S hS F fun p q ↦ ?_
    have hvec (x n z : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v p) q) x) n) z ∘
        Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (m + 2)).castSucc.castSucc) (Fin.last (m + 3)).castSucc) (Fin.last (m + 4))) =
        Fin.snoc (Fin.snoc (Fin.snoc v x) n) z := by
      ext j; cases j using Fin.lastCases with | last => simp | cast j =>
        cases j using Fin.lastCases with | last => simp | cast j =>
          cases j using Fin.lastCases <;> simp
    simp only [liftRelF, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars, eval_fv, hvec, hg]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    constructor
    · rintro ⟨x, _, n, _, z, _, hmp, hmq, hgz⟩
      obtain rfl : x = ExpArith.mUnpair1 p := by rw [← hmp, ExpArith.mUnpair1_mPair hI0]
      obtain rfl : n = ExpArith.mUnpair2 p := by rw [← hmp, ExpArith.mUnpair2_mPair hI0]
      rw [hF, hgz, hmq]
    · rintro rfl
      refine ⟨ExpArith.mUnpair1 p, mUnpair1_le' hI0 p, ExpArith.mUnpair2 p, mUnpair2_le' hI0 p,
        g (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p), ?_,
        ExpArith.mPair_mUnpair hI0 p, (hF p).symm, rfl⟩
      rw [hF]; exact ExpArith.le_mPair_right hI0 _ _
  have hf₀_coded : IsCodedFun M 𝒮 f₀ := lift_coded (fun x ↦ b10F0 (Q x)) f₀ (b10F0RelF P)
    (isSigma0_b10F0RelF hP) (fun _ ↦ rfl) (holds_b10F0RelF_iff hI0 P v S hQ_least)
  have hf₁_coded : IsCodedFun M 𝒮 f₁ := lift_coded (fun x ↦ b10F1 (Q x)) f₁ (b10F1RelF P)
    (isSigma0_b10F1RelF hP) (fun _ ↦ rfl) (holds_b10F1RelF_iff hI0 P v S hQ_least)
  have hf₀_inj : Function.Injective f₀ := fun p₁ p₂ hp ↦ by
    obtain ⟨hx, hn⟩ := ExpArith.mPair_injective hI0 hp
    rw [hx] at hn
    have hn' := b10F0_injective hI0 (hQ_least (ExpArith.mUnpair1 p₂)) hn
    rw [← ExpArith.mPair_mUnpair hI0 p₁, ← ExpArith.mPair_mUnpair hI0 p₂, hx, hn']
  have hf₁_inj : Function.Injective f₁ := fun p₁ p₂ hp ↦ by
    obtain ⟨hx, hn⟩ := ExpArith.mPair_injective hI0 hp
    rw [hx] at hn
    have hn' := b10F1_injective hI0 (hQ_least (ExpArith.mUnpair1 p₂)) hn
    rw [← ExpArith.mPair_mUnpair hI0 p₁, ← ExpArith.mPair_mUnpair hI0 p₂, hx, hn']
  let b₀ : M → M := fun p ↦ ExpArith.mPair (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p + 2)
  let b₀F : L2Formula 2 0 := L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
    (.and (ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0))
      (ExpArith.mPairEqFormula (fv 2) (.add (fv 3) twoT) (fv 1))))
  have hb₀_coded : IsCodedFun M 𝒮 b₀ := by
    refine hRCA.1.isCodedFun_of_isSigma0 b₀F (.bdExLe _ (.bdExLe _ (.and
      (ExpArith.isSigma0_mPairEqFormula _ _ _) (ExpArith.isSigma0_mPairEqFormula _ _ _))))
      Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) b₀ fun p q ↦ ?_
    simp only [b₀F, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Term.eval_add, eval_twoT, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    exact ⟨fun ⟨x, _, n, _, hmp, hmq⟩ ↦ by
        obtain rfl : x = ExpArith.mUnpair1 p := by rw [← hmp, ExpArith.mUnpair1_mPair hI0]
        obtain rfl : n = ExpArith.mUnpair2 p := by rw [← hmp, ExpArith.mUnpair2_mPair hI0]
        exact hmq,
      fun hq ↦ ⟨ExpArith.mUnpair1 p, mUnpair1_le' hI0 p, ExpArith.mUnpair2 p, mUnpair2_le' hI0 p,
        ExpArith.mPair_mUnpair hI0 p, hq⟩⟩
  have hb₁_coded : IsCodedFun M 𝒮 id := hRCA.1.isCodedFun_of_isSigma0 (.eq (fv 0) (fv 1))
    (.eq _ _) Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) id fun _ _ ↦ by
      simp [eval_fv]; rfl
  have hr₀ : Set.range f₀ ∈ 𝒮 := range_mem_of_isRangeBound hRCA.1 hf₀_coded hb₀_coded fun q ↦
    ⟨fun ⟨p, hp⟩ ↦ ⟨p, by
      rw [← hp]; dsimp only [b₀, f₀]
      rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      exact (ExpArith.mPair_mUnpair hI0 p).symm.le.trans
        (mPair_mono_right hI0 _ (b10F0_le_add_two hI0 _ _)), hp⟩,
      fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
  have hr₁ : Set.range f₁ ∈ 𝒮 := range_mem_of_isRangeBound hRCA.1 hf₁_coded hb₁_coded fun q ↦
    ⟨fun ⟨p, hp⟩ ↦ ⟨p, by
      rw [← hp, id_eq]; dsimp only [f₁]
      exact (ExpArith.mPair_mUnpair hI0 p).symm.le.trans (mPair_mono_right hI0 _ (b10F1_le _ _)),
      hp⟩,
      fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
  obtain ⟨h, hh_coded, hh_bij, hh_prop⟩ :=
    hBCB f₀ f₁ hf₀_coded hf₁_coded hf₀_inj hf₁_inj hr₀ hr₁
  let Gh := {p : M | ∃ a : M, p = ExpArith.mPair a (h a)}
  let C : Set M := {x : M | h (ExpArith.mPair x 1) = ExpArith.mPair x 0}
  let sepCF : L2Formula 1 1 := L2Formula.bdExLe (mPairBoundT (fv 0) .one)
    (.and (ExpArith.mPairEqFormula (fv 0) .one (fv 1))
      (L2Formula.bdExLe (mPairBoundT (fv 0) .zero)
        (.and (ExpArith.mPairEqFormula (fv 0) .zero (fv 2))
          (ExpArith.mPairMemFormula 0 (fv 1) (fv 2)))))
  have hC_mem : C ∈ 𝒮 := by
    have hset : C = {x : M | sepCF.Holds (Fin.snoc Fin.elim0 x) ![Gh]} := by
      ext x
      simp only [C, sepCF, Set.mem_ofPred_eq, L2Formula.holds_bdExLe, L2Formula.holds_and,
        ExpArith.holds_mPairEqFormula_iff hI0, ExpArith.holds_mPairMemFormula_iff hI0,
        L2Term.eval_one, L2Term.eval_zero, eval_fv, Matrix.cons_val_zero, Gh, mPair_graph_iff hI0]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      constructor
      · intro hx
        have hb1 : ExpArith.mPair x 1 ≤ (mPairBoundT (fv 0) .one).eval (Fin.snoc Fin.elim0 x) := by
          have hm := mPair_le_mPairBoundT hI0 (fv 0) .one (Fin.snoc Fin.elim0 x)
          simp only [L2Term.eval_one, eval_fv] at hm
          simp (discharger := omega) only [snoc_mk_last] at hm
          exact hm
        have hb0 : ExpArith.mPair x 0 ≤ (mPairBoundT (fv 0) .zero).eval
            (Fin.snoc (Fin.snoc Fin.elim0 x) (ExpArith.mPair x 1)) := by
          have hm := mPair_le_mPairBoundT hI0 (fv 0) .zero
            (Fin.snoc (Fin.snoc Fin.elim0 x) (ExpArith.mPair x 1))
          simp only [L2Term.eval_zero, eval_fv] at hm
          simp (discharger := omega) only [snoc_mk_lt] at hm
          exact hm
        exact ⟨ExpArith.mPair x 1, hb1, rfl, ExpArith.mPair x 0, hb0, rfl, hx⟩
      · rintro ⟨_, _, hp1, _, _, hp0, hh⟩; rw [← hp1, ← hp0] at hh; exact hh
    rw [hset]
    exact ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 sepCF
      (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
          (ExpArith.isSigma0_mPairMemFormula _ _ _))))) Fin.elim0 ![Gh]
      (fun j ↦ by fin_cases j; exact hh_coded)
  have hf₀_fst : ∀ p, ExpArith.mUnpair1 (f₀ p) = ExpArith.mUnpair1 p := fun p ↦
    ExpArith.mUnpair1_mPair hI0 _ _
  have hf₁_fst : ∀ p, ExpArith.mUnpair1 (f₁ p) = ExpArith.mUnpair1 p := fun p ↦
    ExpArith.mUnpair1_mPair hI0 _ _
  refine ⟨C, hC_mem, fun x ↦ ⟨fun hφx ↦ ?_, fun hψx hmem ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := (hiff₁ (Fin.snoc v x) S).mp hφx
    have hqu : Q x (2 * u) := (holds_b10PredF_iff θ₁ θ₂ v S x (2 * u)).mpr (Or.inl ⟨u, rfl, hu⟩)
    obtain ⟨s, hs, hmin⟩ := exists_least_sigma0 hI0 P hP (Fin.snoc v x) S hS ⟨2 * u, hqu⟩
    obtain h_ev | ⟨k', _, rfl⟩ := even_or_odd_of_isigma0 hI0 s
    · obtain ⟨k', rfl⟩ := (isEvenM_iff s).mp h_ev
      exact b10_even_case hI0 (hQ_least x) hs hmin
        (fun p hp ↦ by dsimp only [f₀]; rw [hp]) hf₁_fst
        (fun p hp ↦ by dsimp only [f₁]; rw [hp]) hh_bij.1 hh_prop rfl hh_coded
    · exfalso
      rcases (holds_b10PredF_iff θ₁ θ₂ v S x (2 * k' + 1)).mp hs with ⟨u', hu'⟩ | ⟨u', hu'⟩
      · exact two_mul_ne_two_mul_add_one u' k' hu'.1
      · exact hdisj x ⟨hφx, (hiff₂ (Fin.snoc v x) S).mpr ⟨u', hu'.2⟩⟩
  · obtain ⟨u, hu⟩ := (hiff₂ (Fin.snoc v x) S).mp hψx
    have hqu : Q x (2 * u + 1) :=
      (holds_b10PredF_iff θ₁ θ₂ v S x (2 * u + 1)).mpr (Or.inr ⟨u, rfl, hu⟩)
    obtain ⟨s, hs, hmin⟩ := exists_least_sigma0 hI0 P hP (Fin.snoc v x) S hS ⟨2 * u + 1, hqu⟩
    obtain h_ev | ⟨k', _, rfl⟩ := even_or_odd_of_isigma0 hI0 s
    · obtain ⟨k', rfl⟩ := (isEvenM_iff s).mp h_ev
      rcases (holds_b10PredF_iff θ₁ θ₂ v S x (2 * k')).mp hs with ⟨u', hu'⟩ | ⟨u', hu'⟩
      · exact hdisj x ⟨(hiff₁ (Fin.snoc v x) S).mpr ⟨u', hu'.2⟩, hψx⟩
      · exact two_mul_ne_two_mul_add_one k' u' hu'.1.symm
    · exact b10_odd_case hI0 (hQ_least x) hs hmin hf₀_fst
        (fun p hp ↦ by dsimp only [f₀]; rw [hp])
        (fun p hp ↦ by dsimp only [f₁]; rw [hp]) hh_bij.2 hh_prop rfl hh_coded hmem

/-- **Hirst's Equivalence for Bounded Countable Banach's Theorem**: over $\mathsf{RCA}_0$,
$\mathsf{WKL}_0$ is equivalent to Bounded Countable Banach's Theorem. -/
theorem modelsWKL0_iff_modelsBoundedCountableBanach {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) : ModelsWKL0 M 𝒮 ↔ ModelsBoundedCountableBanach M 𝒮 :=
  ⟨fun hWKL ↦ modelsBoundedCountableBanach_of_modelsWKL0 hWKL,
    modelsWKL0_of_modelsBoundedCountableBanach hRCA⟩

end BoundedBanachToWKL0

section ACA0EquivCountableBanach

/-- Forward direction of Hirst's Countable Banach equivalence: every model of $\mathsf{ACA}_0$
satisfies `ModelsCountableBanach`. -/
theorem modelsCountableBanach_of_modelsACA0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hACA : ModelsACA0 M 𝒮) : ModelsCountableBanach M 𝒮 := by
  intro f₀ f₁ hf₀ hf₁ hf₀_inj hf₁_inj
  exact modelsBoundedCountableBanach_of_modelsWKL0 hACA.modelsWKL0 f₀ f₁ hf₀ hf₁ hf₀_inj hf₁_inj
    (hACA.modelsRangeOfInjections f₀ hf₀ hf₀_inj)
    (hACA.modelsRangeOfInjections f₁ hf₁ hf₁_inj)

/-- Reverse direction of Hirst's Countable Banach equivalence: over $\mathsf{RCA}_0$,
`ModelsCountableBanach` implies $\mathsf{ACA}_0$. -/
theorem modelsACA0_of_modelsCountableBanach {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) (hCB : ModelsCountableBanach M 𝒮) : ModelsACA0 M 𝒮 := by
  classical
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  refine (modelsACA0_iff_modelsRangeOfInjections hRCA).mpr fun φ hφ hφ_inj ↦ ?_
  let Gφ := {p : M | ∃ x : M, p = ExpArith.mPair x (φ x)}
  let f : M → M := fun x ↦ if ExpArith.modM x 2 = 0 then 2 * φ (ExpArith.divM x 2) else x
  let g : M → M := fun m ↦ 2 * m + 1
  let fGr : L2Formula 2 1 := L2Formula.bdExLe (fv 0)
    ((L2Formula.and (.eq (.mul twoT (fv 2)) (fv 0)) (L2Formula.bdExLe (fv 1)
        (.and (.eq (.mul twoT (fv 3)) (fv 1)) (ExpArith.mPairMemFormula 0 (fv 2) (fv 3))))).or
     (.and (.eq (.add (.mul twoT (fv 2)) .one) (fv 0)) (.eq (fv 0) (fv 1))))
  have hf_coded : IsCodedFun M 𝒮 f := by
    refine hRCA.1.isCodedFun_of_isSigma0 fGr (.bdExLe _ (.or (.and (.eq _ _) (.bdExLe _ (.and
      (.eq _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _)))) (.and (.eq _ _) (.eq _ _))))
      Fin.elim0 ![Gφ] (fun j ↦ by fin_cases j; exact hφ) f fun x z ↦ ?_
    simp only [fGr, L2Formula.holds_bdExLe, L2Formula.holds_or, L2Formula.holds_and,
      L2Formula.holds_eq, ExpArith.holds_mPairMemFormula_iff hI0, L2Term.eval_add,
      L2Term.eval_mul, L2Term.eval_one, eval_twoT, eval_fv, Matrix.cons_val_zero, Gφ,
      mPair_graph_iff hI0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rcases even_or_odd_of_isigma0 hI0 x with hk_ev | ⟨k, hkx, rfl⟩
    · obtain ⟨k, rfl⟩ := (isEvenM_iff x).mp hk_ev
      have hkx : k ≤ 2 * k := le_two_mul k
      have hdm := ExpArith.divM_eq_and_modM_eq (a := 2 * k) (b := 2) (q := k) (r := 0)
        (by simp) ExpArith.two_pos
      have hf_ev : f (2 * k) = 2 * φ k := by simp [f, hdm.1, hdm.2]
      constructor
      · rintro ⟨k', _, (⟨hk', w, _, hwz, hφk⟩ | ⟨hk', hxz⟩)⟩
        · obtain rfl := ExpArith.mul_left_cancel_of_pos ExpArith.two_pos hk'
          rw [hf_ev, hφk, hwz]
        · exact absurd hk'.symm (two_mul_ne_two_mul_add_one k k')
      · rintro rfl
        exact ⟨k, hkx, Or.inl ⟨rfl, φ k, by rw [hf_ev]; exact le_two_mul _, hf_ev.symm, rfl⟩⟩
    · have h12 : (1 : M) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
      have hdm := ExpArith.divM_eq_and_modM_eq (a := 2 * k + 1) (b := 2) (q := k) (r := 1)
        rfl h12
      have hf_od : f (2 * k + 1) = 2 * k + 1 := by simp [f, hdm.2, one_ne_zero]
      constructor
      · rintro ⟨k', _, (⟨hk', _⟩ | ⟨_, hxz⟩)⟩
        · exact absurd hk' (two_mul_ne_two_mul_add_one k' k)
        · exact hf_od.trans hxz
      · rintro rfl; exact ⟨k, hkx, Or.inr ⟨rfl, hf_od.symm⟩⟩
  have hg_coded : IsCodedFun M 𝒮 g := by
    refine hRCA.1.isCodedFun_of_isSigma0 (.eq (fv 1) (.add (.mul twoT (fv 0)) .one))
      (.eq _ _) Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) g fun m n ↦ by
      simp only [L2Formula.holds_eq, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, eval_twoT,
        eval_fv, g]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]; exact eq_comm
  have hf_even : ∀ k, f (2 * k) = 2 * φ k := fun k ↦ by
    have hdm := ExpArith.divM_eq_and_modM_eq (a := 2 * k) (b := 2) (q := k) (r := 0)
      (by simp) ExpArith.two_pos
    simp [f, hdm.1, hdm.2]
  have hf_odd : ∀ k, f (2 * k + 1) = 2 * k + 1 := fun k ↦ by
    have h12 : (1 : M) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
    have hdm := ExpArith.divM_eq_and_modM_eq (a := 2 * k + 1) (b := 2) (q := k) (r := 1) rfl h12
    simp [f, hdm.2, one_ne_zero]
  have hf_inj : Function.Injective f := fun x₁ x₂ hfx ↦ by
    rcases even_or_odd_of_isigma0 hI0 x₁ with he₁ | ⟨k₁, _, rfl⟩ <;>
      rcases even_or_odd_of_isigma0 hI0 x₂ with he₂ | ⟨k₂, _, rfl⟩
    · obtain ⟨k₁, rfl⟩ := (isEvenM_iff x₁).mp he₁
      obtain ⟨k₂, rfl⟩ := (isEvenM_iff x₂).mp he₂
      rw [hf_even, hf_even] at hfx
      rw [hφ_inj (ExpArith.mul_left_cancel_of_pos ExpArith.two_pos hfx)]
    · obtain ⟨k₁, rfl⟩ := (isEvenM_iff x₁).mp he₁
      rw [hf_even, hf_odd] at hfx; exact absurd hfx (two_mul_ne_two_mul_add_one _ _)
    · obtain ⟨k₂, rfl⟩ := (isEvenM_iff x₂).mp he₂
      rw [hf_odd, hf_even] at hfx; exact absurd hfx.symm (two_mul_ne_two_mul_add_one _ _)
    · rw [hf_odd, hf_odd] at hfx; exact hfx
  have hg_inj : Function.Injective g := fun m₁ m₂ hm ↦
    ExpArith.mul_left_cancel_of_pos ExpArith.two_pos (ExpArith.add_right_cancel' hm)
  obtain ⟨h, hh_coded, hh_bij, hh_prop⟩ := hCB f g hf_coded hg_coded hf_inj hg_inj
  have hrange_iff : ∀ y : M, y ∈ Set.range φ ↔ h (2 * (2 * y) + 1) ≠ 2 * y := fun y ↦ by
    constructor
    · rintro ⟨k, rfl⟩ heq
      have h2k_not_g : ∀ m, g m ≠ 2 * k := fun m hm ↦ (two_mul_ne_two_mul_add_one k m) hm.symm
      have hh2k : h (2 * k) = 2 * φ k := by
        rcases hh_prop (2 * k) (h (2 * k)) rfl with hf0 | hg1
        · rw [← hf0, hf_even]
        · exact (h2k_not_g _ hg1).elim
      have hinj := hh_bij.1 (heq.trans hh2k.symm)
      exact (two_mul_ne_two_mul_add_one k (2 * φ k)) hinj.symm
    · intro hne
      by_contra hy
      have h2y_not_f : ∀ x, f x ≠ 2 * y := fun x hx ↦ by
        rcases even_or_odd_of_isigma0 hI0 x with he | ⟨k, _, rfl⟩
        · obtain ⟨k, rfl⟩ := (isEvenM_iff x).mp he
          rw [hf_even] at hx; exact hy ⟨k, ExpArith.mul_left_cancel_of_pos ExpArith.two_pos hx⟩
        · rw [hf_odd] at hx; exact two_mul_ne_two_mul_add_one y k hx.symm
      obtain ⟨m, hm⟩ := hh_bij.2 (2 * y)
      rcases hh_prop m (2 * y) hm with hf0 | hg1
      · exact h2y_not_f m hf0
      · exact hne (by dsimp only [g] at hg1; rwa [hg1])
  let Gh := {p : M | ∃ a : M, p = ExpArith.mPair a (h a)}
  let memF : L2Formula 1 1 :=
    .not (ExpArith.mPairMemFormula 0 (.add (.mul twoT (.mul twoT (fv 0))) .one) (.mul twoT (fv 0)))
  have hset : Set.range φ = {y : M | memF.Holds (Fin.snoc Fin.elim0 y) ![Gh]} := by
    ext y
    simp only [Set.mem_ofPred_eq, memF, L2Formula.holds_not,
      ExpArith.holds_mPairMemFormula_iff hI0, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one,
      eval_twoT, eval_fv]
    simp (discharger := omega) only [snoc_mk_last]
    have h0' : (![Gh] : Fin 1 → Set M) 0 = Gh := rfl
    rw [h0', mPair_graph_iff hI0]
    exact hrange_iff y
  rw [hset]
  exact ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 memF
    (.not (ExpArith.isSigma0_mPairMemFormula _ _ _)) Fin.elim0 ![Gh]
    (fun j ↦ by fin_cases j; exact hh_coded)

/-- **Hirst's Equivalence for Countable Banach's Theorem**: over $\mathsf{RCA}_0$,
$\mathsf{ACA}_0$ is equivalent to Countable Banach's Theorem. -/
theorem modelsACA0_iff_modelsCountableBanach {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) : ModelsACA0 M 𝒮 ↔ ModelsCountableBanach M 𝒮 :=
  ⟨fun hACA ↦ modelsCountableBanach_of_modelsACA0 hACA, modelsACA0_of_modelsCountableBanach hRCA⟩

end ACA0EquivCountableBanach

section Witnesses

/-- Positive witness: the full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies
`ModelsCountableBanach`. -/
theorem modelsCountableBanach_nat_univ : ModelsCountableBanach ℕ Set.univ :=
  modelsCountableBanach_of_modelsACA0 modelsACA0_nat_univ

/-- Negative witness: the computable $\omega$-model $\mathsf{REC}$ (`computableOmegaModel`)
refutes `ModelsCountableBanach`. -/
theorem not_modelsCountableBanach_computableOmegaModel :
    ¬ ModelsCountableBanach ℕ computableOmegaModel :=
  fun h ↦ not_modelsACA0_nat_computableOmegaModel
    (modelsACA0_of_modelsCountableBanach modelsRCA0_nat_computableOmegaModel h)

/-- Positive witness: the full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies
`ModelsBoundedCountableBanach`. -/
theorem modelsBoundedCountableBanach_nat_univ : ModelsBoundedCountableBanach ℕ Set.univ :=
  modelsBoundedCountableBanach_of_modelsWKL0 modelsWKL0_nat_univ

/-- Negative witness: the computable $\omega$-model $\mathsf{REC}$ (`computableOmegaModel`)
refutes `ModelsBoundedCountableBanach`. -/
theorem not_modelsBoundedCountableBanach_computableOmegaModel :
    ¬ ModelsBoundedCountableBanach ℕ computableOmegaModel :=
  fun h ↦ not_modelsWKL0_computableOmegaModel
    (modelsWKL0_of_modelsBoundedCountableBanach modelsRCA0_nat_computableOmegaModel h)

end Witnesses

end Papers.arxiv_2303_05355
