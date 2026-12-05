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

public import Papers.arxiv_2303_05355.Introduction

import Mathlib.Tactic.FinCases

/-!
# Bounded Countable Banach's Theorem from Weak König's Lemma

This module proves the forward direction of Hirst's characterization of Bounded Countable
Banach's Theorem (`modelsBoundedCountableBanach_of_modelsWKL0`) from Weak König's Lemma
(`ModelsWKL0`) over $\mathsf{RCA}_0$, following Section 1 and Section 4 of Jeffry L. Hirst and
Carl Mummert, *Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v1`).

Given coded injections $f_0, f_1 : M \to M$ whose ranges exist in $\mathcal{S}$ and a coded
range-bounding function $b_1$ for $f_1$, we construct an infinite prefix-closed coded binary tree
of Banach partition decisions in $\mathcal{S}$ using $\Delta^0_1$-comprehension and $\Sigma^0_1$
bounding (`ModelsBSigma 1`), establish infinity of the tree via coded graph paths and finite
pigeonhole in $\mathsf{I}\Sigma^0_0$ (`ExpArith.pigeonhole_seqAt_of_isigma0`), and extract a
coded bijection $h : M \to M$ satisfying $h(m) = n \to f_0(m) = n \lor f_1(n) = m$.

## Main declarations

- `IsBanachPrefix`, `isBanachPrefix_iff`, `banachTree_inf`: coded finite prefix conditions for the
  Banach partition tree and proof that every finite level $N$ is inhabited in $\mathsf{RCA}_0$.
- `modelsBoundedCountableBanach_of_modelsWKL0`: every model of $\mathsf{WKL}_0$ satisfies
  `ModelsBoundedCountableBanach`.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 1 & Section 5):
  - `Theorem \ref{t:hirst2}` (lines 138–145): forward direction
    `modelsBoundedCountableBanach_of_modelsWKL0`.
  - `Proposition \ref{WKLbBN}` (lines 716–762): coded binary tree of Banach decisions
    (`IsBanachPrefix`, `banachTree_inf`) and infinite branch extraction.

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

private def map₂ {n : ℕ} (a b : Fin n) : Fin 2 → Fin n | ⟨0, _⟩ => a | ⟨1, _⟩ => b
private theorem map₂_0 {n : ℕ} (a b : Fin n) {h : 0 < 2} : map₂ a b ⟨0, h⟩ = a := rfl
private theorem map₂_1 {n : ℕ} (a b : Fin n) {h : 1 < 2} : map₂ a b ⟨1, h⟩ = b := rfl

private def map₃ {n : ℕ} (a b c : Fin n) : Fin 3 → Fin n
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
private theorem map₃_0 {n : ℕ} (a b c : Fin n) {h : 0 < 3} : map₃ a b c ⟨0, h⟩ = a := rfl
private theorem map₃_1 {n : ℕ} (a b c : Fin n) {h : 1 < 3} : map₃ a b c ⟨1, h⟩ = b := rfl
private theorem map₃_2 {n : ℕ} (a b c : Fin n) {h : 2 < 3} : map₃ a b c ⟨2, h⟩ = c := rfl

private theorem mPair_graph_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f : M → M) (x y : M) :
    ExpArith.mPair x y ∈ {p : M | ∃ a : M, p = ExpArith.mPair a (f a)} ↔ f x = y := by
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 ha; rfl,
    fun h ↦ ⟨x, by rw [h]⟩⟩

private theorem le_bound_of_isRangeBound {M : Type*} [LE M] {f b : M → M}
    (hf : Function.Injective f) (hb : IsRangeBound f b) {t n : M} (htn : f t = n) :
    t ≤ b n := by
  obtain ⟨s, hs, hsn⟩ := (isRangeBound_iff.mp hb n).mp ⟨t, htn⟩
  exact (hf (hsn.trans htn.symm)) ▸ hs

private theorem mUnpair1_le' {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (p : M) : ExpArith.mUnpair1 p ≤ p :=
  (ExpArith.le_mPair_left hI0 _ _).trans_eq (ExpArith.mPair_mUnpair hI0 p)

private theorem mUnpair2_le' {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (p : M) : ExpArith.mUnpair2 p ≤ p :=
  (ExpArith.le_mPair_right hI0 _ _).trans_eq (ExpArith.mPair_mUnpair hI0 p)

end Helpers

section WKL0ToBoundedBanach

private def banachBoundsF : L2Formula 2 5 :=
  L2Formula.bdAllLt (fv 0)
    (.and (L2Formula.bdExLt (fv 1) (ExpArith.mPairMemFormula 4 (fv 2) (fv 3)))
      (.and (L2Formula.bdExLt (fv 1) (ExpArith.mPairMemFormula 0 (fv 2) (fv 3)))
        (L2Formula.bdAllLt (fv 1) (L2Formula.imp (ExpArith.mPairMemFormula 0 (fv 2) (fv 3))
          (L2Formula.bdExLt (fv 1) (ExpArith.mPairMemFormula 1 (fv 3) (fv 4)))))))

private theorem isSigma0_banachBoundsF : banachBoundsF.IsSigma0 :=
  .bdAllLt _ (.and (.bdExLt _ (ExpArith.isSigma0_mPairMemFormula _ _ _))
    (.and (.bdExLt _ (ExpArith.isSigma0_mPairMemFormula _ _ _))
      (.bdAllLt _ (.imp (ExpArith.isSigma0_mPairMemFormula _ _ _)
        (.bdExLt _ (ExpArith.isSigma0_mPairMemFormula _ _ _))))))

private theorem holds_banachBoundsF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f₀ f₁ b₁ : M → M) (N B : M) :
    banachBoundsF.Holds (Fin.snoc (Fin.snoc Fin.elim0 N) B)
        ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
          {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
          Set.range f₀, Set.range f₁,
          {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}] ↔
      ∀ m < N, b₁ m < B ∧ f₀ m < B ∧ f₁ (f₀ m) < B := by
  let S : Fin 5 → Set M := ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
    {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)}, Set.range f₀, Set.range f₁,
    {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}]
  have h0 : S 0 = {p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)} := rfl
  have h1 : S 1 = {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)} := rfl
  have h4 : S 4 = {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)} := rfl
  change banachBoundsF.Holds (Fin.snoc (Fin.snoc Fin.elim0 N) B) S ↔ _
  simp only [banachBoundsF, L2Formula.holds_bdAllLt, L2Formula.holds_and, L2Formula.holds_bdExLt,
    L2Formula.holds_imp, ExpArith.holds_mPairMemFormula_iff hI0, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  rw [h0, h1, h4]; simp only [mPair_graph_iff hI0]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨⟨u, hu, hbu⟩, ⟨y, hy, hfy⟩, hfz⟩ ↦ ⟨hbu ▸ hu, hfy ▸ hy,
        let ⟨z, hz, hfz'⟩ := hfz y hy hfy; by rw [hfy, hfz']; exact hz⟩,
      fun ⟨hb1, hf0, hf1⟩ ↦ ⟨⟨b₁ m, hb1, rfl⟩, ⟨f₀ m, hf0, rfl⟩,
        fun y _ hy ↦ ⟨f₁ (f₀ m), hf1, by rw [hy]⟩⟩⟩

private theorem exists_banachBounds {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) {f₀ f₁ b₁ : M → M}
    (hf₀ : IsCodedFun M 𝒮 f₀) (hf₁ : IsCodedFun M 𝒮 f₁) (hb₁ : IsCodedFun M 𝒮 b₁) (N : M) :
    ∃ B : M, banachBoundsF.Holds (Fin.snoc (Fin.snoc Fin.elim0 N) B)
      ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
        {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
        Set.range f₀, Set.range f₁,
        {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}] := by
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  have hB1 : ModelsBSigma 1 M 𝒮 := ModelsISigma.modelsBSigma_one hI0 hRCA.2
  have bound_fun : ∀ (g : M → M), IsCodedFun M 𝒮 g → ∀ a : M, ∃ B : M, ∀ x < a, g x < B := by
    intro g hg a
    let Gg := {p : M | ∃ x : M, p = ExpArith.mPair x (g x)}
    obtain ⟨B, hB⟩ := hB1 (ExpArith.mPairMemFormula 0 (fv 0) (fv 1))
      (.of_isSigma0 (ExpArith.isSigma0_mPairMemFormula _ _ _)) Fin.elim0 ![Gg]
      (fun j ↦ by fin_cases j; exact hg) a fun x _ ↦ ⟨g x, by
        simp only [ExpArith.holds_mPairMemFormula_iff hI0, eval_fv, snoc_mk_last,
          Matrix.cons_val_zero]
        exact (mPair_graph_iff hI0 g x (g x)).mpr rfl⟩
    refine ⟨B, fun x hx ↦ ?_⟩
    obtain ⟨y, hyB, hy⟩ := hB x hx
    simp only [ExpArith.holds_mPairMemFormula_iff hI0, eval_fv, Matrix.cons_val_zero] at hy
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last] at hy
    rw [mPair_graph_iff hI0] at hy
    exact hy ▸ hyB
  obtain ⟨M₁, hM₁⟩ := bound_fun b₁ hb₁ N
  obtain ⟨F₀, hF₀⟩ := bound_fun f₀ hf₀ N
  obtain ⟨F₁, hF₁⟩ := bound_fun f₁ hf₁ F₀
  refine ⟨M₁ + F₀ + F₁, (holds_banachBoundsF_iff hI0 f₀ f₁ b₁ N _).mpr fun m hm ↦ ?_⟩
  exact ⟨lt_of_lt_of_le (hM₁ m hm) (le_trans le_self_add le_self_add),
    lt_of_lt_of_le (hF₀ m hm) (le_trans le_add_self le_self_add),
    lt_of_lt_of_le (hF₁ (f₀ m) (hF₀ m hm)) le_add_self⟩

private def banachHasIIF : L2Formula 2 5 :=
  L2Formula.bdExLt (fv 0) (.and (ExpArith.mPairMemFormula 4 (fv 1) (fv 2))
    (L2Formula.bdExLe (fv 2) (.and (ExpArith.mPairMemFormula 1 (fv 3) (fv 1))
      (.not (.mem 2 (fv 3))))))

private def banachStepF : L2Formula 3 5 :=
  L2Formula.bdExLt (fv 0)
    (.and (ExpArith.mPairMemFormula 0 (fv 1) (fv 3)) (ExpArith.mPairMemFormula 1 (fv 3) (fv 2)))

private theorem isSigma0_banachHasIIF : banachHasIIF.IsSigma0 :=
  .bdExLt _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
    (.bdExLe _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.not (.mem _ _)))))

private theorem isSigma0_banachStepF : banachStepF.IsSigma0 :=
  .bdExLt _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
    (ExpArith.isSigma0_mPairMemFormula _ _ _))

private theorem holds_banachHasIIF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f₀ f₁ b₁ : M → M) {B m : M} (hb₁ : b₁ m < B) :
    banachHasIIF.Holds (Fin.snoc (Fin.snoc Fin.elim0 B) m)
        ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
          {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
          Set.range f₀, Set.range f₁,
          {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}] ↔
      ∃ t ≤ b₁ m, f₁ t = m ∧ t ∉ Set.range f₀ := by
  let S : Fin 5 → Set M := ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
    {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)}, Set.range f₀, Set.range f₁,
    {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}]
  have h1 : S 1 = {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)} := rfl
  have h2 : S 2 = Set.range f₀ := rfl
  have h4 : S 4 = {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)} := rfl
  change banachHasIIF.Holds (Fin.snoc (Fin.snoc Fin.elim0 B) m) S ↔ _
  simp only [banachHasIIF, L2Formula.holds_bdExLt, L2Formula.holds_and, L2Formula.holds_bdExLe,
    L2Formula.holds_not, L2Formula.holds_mem, ExpArith.holds_mPairMemFormula_iff hI0, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  rw [h1, h2, h4]; simp only [mPair_graph_iff hI0]
  exact ⟨fun ⟨_, _, rfl, t, ht, hft, hnt⟩ ↦ ⟨t, ht, hft, hnt⟩,
    fun ⟨t, ht, hft, hnt⟩ ↦ ⟨b₁ m, hb₁, rfl, t, ht, hft, hnt⟩⟩

private theorem holds_banachStepF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f₀ f₁ b₁ : M → M) {B m n : M} (hf₀ : f₀ m < B) :
    banachStepF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 B) m) n)
        ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
          {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
          Set.range f₀, Set.range f₁,
          {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}] ↔
      f₁ (f₀ m) = n := by
  let S : Fin 5 → Set M := ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
    {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)}, Set.range f₀, Set.range f₁,
    {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}]
  have h0 : S 0 = {p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)} := rfl
  have h1 : S 1 = {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)} := rfl
  change banachStepF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 B) m) n) S ↔ _
  simp only [banachStepF, L2Formula.holds_bdExLt, L2Formula.holds_and,
    ExpArith.holds_mPairMemFormula_iff hI0, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  rw [h0, h1]; simp only [mPair_graph_iff hI0]
  exact ⟨fun ⟨_, _, rfl, hf1⟩ ↦ hf1, fun hf1 ↦ ⟨f₀ m, hf₀, rfl, hf1⟩⟩

private def banachCondF : L2Formula 3 5 :=
  let hasII := banachHasIIF.renameVars (map₂ ⟨2, by omega⟩ ⟨3, by omega⟩)
  let stepMN := banachStepF.renameVars (map₃ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩)
  let stepNM := banachStepF.renameVars (map₃ ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩)
  .and (L2Formula.bdAllLt (fv 0) (.imp (.not (.mem 3 (fv 3)))
      (ExpArith.seqAtEqFormula .one (fv 1) (fv 3) .zero)))
    (.and (L2Formula.bdAllLt (fv 0) (.imp hasII (ExpArith.seqAtEqFormula .one (fv 1) (fv 3) .one)))
      (.and (L2Formula.bdAllLt (fv 0) (L2Formula.bdAllLt (fv 0).lift
          (.imp (ExpArith.seqAtEqFormula .one (fv 1) (fv 3) .zero)
            (.imp (ExpArith.seqAtEqFormula .one (fv 1) (fv 4) .one) (.not stepMN)))))
        (L2Formula.bdAllLt (fv 0) (L2Formula.bdAllLt (fv 0).lift
          (.imp (ExpArith.seqAtEqFormula .one (fv 1) (fv 3) .zero)
            (.imp (ExpArith.seqAtEqFormula .one (fv 1) (fv 4) .one) (.not stepNM)))))))

private theorem isSigma0_banachCondF : banachCondF.IsSigma0 :=
  .and (.bdAllLt _ (.imp (.not (.mem _ _)) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)))
    (.and (.bdAllLt _ (.imp (isSigma0_banachHasIIF.renameVars _)
        (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)))
      (.and (.bdAllLt _ (.bdAllLt _ (.imp (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
          (.imp (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
            (.not (isSigma0_banachStepF.renameVars _))))))
        (.bdAllLt _ (.bdAllLt _ (.imp (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
          (.imp (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
            (.not (isSigma0_banachStepF.renameVars _))))))))

/-- Finite prefix condition $c < 2^N$ for the Banach decision tree associated to injections
$f_0, f_1$ and range bound $b_1$ of $f_1$: clauses (i)–(iv) on indices below $N$. -/
def IsBanachPrefix {M : Type*} [ExpArith M] (f₀ f₁ b₁ : M → M) (N c : M) : Prop :=
  (∀ m < N, m ∉ Set.range f₁ → ExpArith.seqAt 1 c m = 0) ∧
  (∀ m < N, (∃ t ≤ b₁ m, f₁ t = m ∧ t ∉ Set.range f₀) → ExpArith.seqAt 1 c m = 1) ∧
  (∀ m < N, ∀ n < N, ExpArith.seqAt 1 c m = 0 → ExpArith.seqAt 1 c n = 1 → f₁ (f₀ m) ≠ n) ∧
  (∀ m < N, ∀ n < N, ExpArith.seqAt 1 c m = 0 → ExpArith.seqAt 1 c n = 1 → f₁ (f₀ n) ≠ m)

@[simp, grind =] theorem isBanachPrefix_iff {M : Type*} [ExpArith M]
    {f₀ f₁ b₁ : M → M} {N c : M} :
    IsBanachPrefix f₀ f₁ b₁ N c ↔
      (∀ m < N, m ∉ Set.range f₁ → ExpArith.seqAt 1 c m = 0) ∧
      (∀ m < N, (∃ t ≤ b₁ m, f₁ t = m ∧ t ∉ Set.range f₀) → ExpArith.seqAt 1 c m = 1) ∧
      (∀ m < N, ∀ n < N, ExpArith.seqAt 1 c m = 0 → ExpArith.seqAt 1 c n = 1 → f₁ (f₀ m) ≠ n) ∧
      (∀ m < N, ∀ n < N, ExpArith.seqAt 1 c m = 0 → ExpArith.seqAt 1 c n = 1 → f₁ (f₀ n) ≠ m) :=
  by rfl

private theorem holds_banachCondF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f₀ f₁ b₁ : M → M) {N c B : M}
    (hB : banachBoundsF.Holds (Fin.snoc (Fin.snoc Fin.elim0 N) B)
      ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
        {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
        Set.range f₀, Set.range f₁,
        {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}]) :
    banachCondF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) c) B)
        ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
          {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
          Set.range f₀, Set.range f₁,
          {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}] ↔
      IsBanachPrefix f₀ f₁ b₁ N c := by
  have hB' := (holds_banachBoundsF_iff hI0 f₀ f₁ b₁ N B).mp hB
  have hvec2 (m : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) c) B) m ∘
      map₂ ⟨2, by omega⟩ ⟨3, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 B) m := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
      snoc_mk_lt, snoc_mk_last]
  have hvec3a (m n : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) c) B)
      m) n ∘ map₃ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩) =
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 B) m) n := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₃_0, map₃_1,
      map₃_2, snoc_mk_lt, snoc_mk_last]
  have hvec3b (m n : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) c) B)
      m) n ∘ map₃ ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩) =
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 B) n) m := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₃_0, map₃_1,
      map₃_2, snoc_mk_lt, snoc_mk_last]
  simp only [banachCondF, L2Formula.holds_and, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
    L2Formula.holds_not, L2Formula.holds_mem, ExpArith.holds_seqAtEqFormula_iff hI0,
    L2Formula.holds_renameVars, L2Term.eval_one, L2Term.eval_zero, L2Term.eval_lift, eval_fv,
    Matrix.cons_val_three]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  simp only [hvec2, hvec3a, hvec3b]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun m ↦ imp_congr_right fun hm ↦ ?_)
    (and_congr (forall_congr' fun m ↦ imp_congr_right fun hm ↦ forall_congr' fun n ↦
        imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
      (forall_congr' fun m ↦ imp_congr_right fun _ ↦ forall_congr' fun n ↦
        imp_congr_right fun hn ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_))
  · rw [holds_banachHasIIF_iff hI0 f₀ f₁ b₁ (hB' m hm).1]
  · rw [holds_banachStepF_iff hI0 f₀ f₁ b₁ (hB' m hm).2.1]
  · rw [holds_banachStepF_iff hI0 f₀ f₁ b₁ (hB' n hn).2.1]

private def banachReachIIF : L2Formula 3 5 :=
  let tN : L2Term 3 := fv 0
  let hasIIv0 := banachHasIIF.renameVars (map₂ ⟨1, by omega⟩ ⟨5, by omega⟩)
  let stepUV := banachStepF.renameVars (map₃ ⟨1, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩)
  L2Formula.bdExLe tN (L2Formula.bdExLt (.exp2 (.mul tN.lift (.add tN.lift .one)))
    (.and (L2Formula.bdExLt tN.lift.lift
        (.and (ExpArith.seqAtEqFormula tN.lift.lift.lift (fv 4).lift .zero (fv 5)) hasIIv0))
      (.and (L2Formula.bdAllLt (fv 3).lift
          (L2Formula.bdExLt tN.lift.lift.lift (L2Formula.bdExLt tN.lift.lift.lift.lift
            (.and (ExpArith.seqAtEqFormula tN.lift.lift.lift.lift.lift (fv 4).lift.lift.lift
                (fv 5) (fv 6))
              (.and (ExpArith.seqAtEqFormula tN.lift.lift.lift.lift.lift (fv 4).lift.lift.lift
                  (.add (fv 5) .one) (fv 7)) stepUV)))))
        (ExpArith.seqAtEqFormula tN.lift.lift (fv 4) (fv 3).lift (fv 2).lift.lift))))

private theorem isSigma0_banachReachIIF : banachReachIIF.IsSigma0 :=
  .bdExLe _ (.bdExLt _ (.and (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
      (isSigma0_banachHasIIF.renameVars _)))
    (.and (.bdAllLt _ (.bdExLt _ (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
        (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_banachStepF.renameVars _))))))
      (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))

private theorem holds_banachReachIIF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f₀ f₁ b₁ : M → M) {N B : M}
    (hB : banachBoundsF.Holds (Fin.snoc (Fin.snoc Fin.elim0 N) B)
      ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
        {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
        Set.range f₀, Set.range f₁,
        {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}]) (m : M) :
    banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
        ![{p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)},
          {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)},
          Set.range f₀, Set.range f₁,
          {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}] ↔
      ∃ k ≤ N, ∃ seq < ExpArith.exp2 (N * (N + 1)),
        (ExpArith.seqAt N seq 0 < N ∧
          ∃ t ≤ b₁ (ExpArith.seqAt N seq 0),
            f₁ t = ExpArith.seqAt N seq 0 ∧ t ∉ Set.range f₀) ∧
        (∀ i < k, ExpArith.seqAt N seq i < N ∧ ExpArith.seqAt N seq (i + 1) < N ∧
          f₁ (f₀ (ExpArith.seqAt N seq i)) = ExpArith.seqAt N seq (i + 1)) ∧
        ExpArith.seqAt N seq k = m := by
  have hB' := (holds_banachBoundsF_iff hI0 f₀ f₁ b₁ N B).mp hB
  have hvec0 (k seq v₀ : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m) k) seq) v₀ ∘
        map₂ ⟨1, by omega⟩ ⟨5, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 B) v₀ := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
      snoc_mk_lt, snoc_mk_last]
  have hvecS (k seq i u v : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc Fin.elim0 N) B) m) k) seq) i) u) v ∘
        map₃ ⟨1, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩) =
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 B) u) v := by
    ext j; fin_cases j <;> simp (discharger := omega) only [Function.comp_def, map₃_0, map₃_1,
      map₃_2, snoc_mk_lt, snoc_mk_last]
  simp only [banachReachIIF, L2Formula.holds_bdExLe, L2Formula.holds_bdExLt, L2Formula.holds_and,
    L2Formula.holds_bdAllLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_renameVars,
    L2Term.eval_lift, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add, L2Term.eval_one,
    L2Term.eval_zero, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  simp only [hvec0, hvecS]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ exists_congr fun seq ↦
    and_congr_right fun _ ↦ and_congr ?_ (and_congr (forall_congr' fun i ↦
      imp_congr_right fun _ ↦ ?_) Iff.rfl)
  · constructor
    · rintro ⟨v₀, hv₀N, hv₀eq, hii⟩
      rw [holds_banachHasIIF_iff hI0 f₀ f₁ b₁ (hB' v₀ hv₀N).1] at hii
      exact ⟨hv₀eq ▸ hv₀N, hv₀eq ▸ hii⟩
    · rintro ⟨h0N, hii⟩
      refine ⟨ExpArith.seqAt N seq 0, h0N, rfl, ?_⟩
      rwa [holds_banachHasIIF_iff hI0 f₀ f₁ b₁ (hB' _ h0N).1]
  · constructor
    · rintro ⟨u, huN, v, hvN, hueq, hveq, hst⟩
      rw [holds_banachStepF_iff hI0 f₀ f₁ b₁ (hB' u huN).2.1] at hst
      exact ⟨hueq ▸ huN, hveq ▸ hvN, hueq ▸ hveq ▸ hst⟩
    · rintro ⟨huN, hvN, hst⟩
      refine ⟨ExpArith.seqAt N seq i, huN, ExpArith.seqAt N seq (i + 1), hvN, rfl, rfl, ?_⟩
      rwa [holds_banachStepF_iff hI0 f₀ f₁ b₁ (hB' _ huN).2.1]

private theorem banach_path_lt_length {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {f₀ f₁ b₁ : M → M}
    (hf₀_inj : Function.Injective f₀) (hf₁_inj : Function.Injective f₁)
    {N k seq m : M} (hk : k ≤ N) (hm : m < N)
    (h0 : ∃ t ≤ b₁ (ExpArith.seqAt N seq 0), f₁ t = ExpArith.seqAt N seq 0 ∧ t ∉ Set.range f₀)
    (hstep : ∀ i < k, ExpArith.seqAt N seq i < N ∧ ExpArith.seqAt N seq (i + 1) < N ∧
      f₁ (f₀ (ExpArith.seqAt N seq i)) = ExpArith.seqAt N seq (i + 1))
    (hm_eq : ExpArith.seqAt N seq k = m) : k < N := by
  by_contra hk_ge
  have hkN : k = N := le_antisymm hk (not_lt.mp hk_ge)
  rw [hkN] at hstep hm_eq
  have hall_lt : ∀ i < N + 1, ExpArith.seqAt N seq i < N := fun i hi ↦ by
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hilt | rfl
    · exact (hstep i hilt).1
    · exact hm_eq ▸ hm
  obtain ⟨i₁, j₁, hij, hjN1, heq₁⟩ := ExpArith.pigeonhole_seqAt_of_isigma0 hI0 hall_lt
  let dupF : L2Formula 3 0 :=
    .and (.le (fv 2) (fv 0)) (L2Formula.bdExLe (fv 0) (.and (L2Formula.lt (fv 2).lift (fv 3))
      (L2Formula.bdExLt (fv 0).lift.lift (.and
        (ExpArith.seqAtEqFormula (fv 0).lift.lift (fv 1).lift.lift (fv 2).lift.lift (fv 4))
        (ExpArith.seqAtEqFormula (fv 0).lift.lift (fv 1).lift.lift (fv 3).lift (fv 4))))))
  let v0 : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 N) seq
  have hdup_ev : ∀ i : M, dupF.Holds (Fin.snoc v0 i) Fin.elim0 ↔
      i ≤ N ∧ ∃ j ≤ N, i < j ∧ ExpArith.seqAt N seq i = ExpArith.seqAt N seq j := fun i ↦ by
    simp only [dupF, L2Formula.holds_and, L2Formula.holds_le, L2Formula.holds_bdExLe,
      L2Formula.holds_lt, L2Formula.holds_bdExLt, ExpArith.holds_seqAtEqFormula_iff hI0,
      L2Term.eval_lift, eval_fv, v0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    exact and_congr_right fun _ ↦ exists_congr fun j ↦ and_congr_right fun hjN ↦
      and_congr_right fun hij ↦ ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦
        ⟨ExpArith.seqAt N seq i, hall_lt i (lt_trans hij
          (lt_of_le_of_lt hjN (ExpArith.lt_add_one N))), rfl, h.symm⟩⟩
  obtain ⟨i₀, hi₀, hi₀_min⟩ := exists_least_sigma0 hI0 dupF
    (.and (.le _ _) (.bdExLe _ (.and (.lt _ _) (.bdExLt _
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
        (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))))
    v0 Fin.elim0 (fun j ↦ Fin.elim0 j) ⟨i₁, (hdup_ev i₁).mpr ⟨le_of_lt (lt_of_lt_of_le hij
      (ExpArith.lt_add_one_iff.mp hjN1)), j₁, ExpArith.lt_add_one_iff.mp hjN1, hij, heq₁⟩⟩
  obtain ⟨hi₀N, j, hjN, hi₀j, heq⟩ := (hdup_ev i₀).mp hi₀
  obtain ⟨j', hj'⟩ := exists_add_of_le
    (show (1 : M) ≤ j by simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_lt zero_le hi₀j))
  have hj'eq : j = j' + 1 := by rw [hj', add_comm]
  have hj'N : j' < N := ExpArith.add_one_le_iff.mp (hj'eq ▸ hjN)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ i₀) with rfl | hi₀_pos
  · obtain ⟨t, _, hft, hno_s⟩ := h0
    have hf0t : f₀ (ExpArith.seqAt N seq j') = t :=
      hf₁_inj (by rw [(hstep j' hj'N).2.2, ← hj'eq, ← heq, hft])
    exact hno_s ⟨ExpArith.seqAt N seq j', hf0t⟩
  · obtain ⟨i', hi'⟩ := exists_add_of_le
      (show (1 : M) ≤ i₀ by simpa using ExpArith.add_one_le_iff.mpr hi₀_pos)
    have hi'eq : i₀ = i' + 1 := by rw [hi', add_comm]
    have hi'j' : i' < j' := by
      rw [hi'eq, hj'eq] at hi₀j
      by_contra hge; exact not_lt_of_ge (add_le_add (not_lt.mp hge) le_rfl) hi₀j
    have hi'N : i' < N := lt_of_lt_of_le (hi'eq ▸ ExpArith.lt_add_one i') hi₀N
    exact hi₀_min i' (hi'eq ▸ ExpArith.lt_add_one i') ((hdup_ev i').mpr ⟨le_of_lt hi'N, j',
      le_of_lt hj'N, hi'j', hf₀_inj (hf₁_inj (by
        rw [(hstep i' hi'N).2.2, (hstep j' hj'N).2.2, ← hi'eq, ← hj'eq, heq]))⟩)

/-- Every finite level $N$ of the Banach decision tree for coded injections $f_0, f_1$ with ranges
in $\mathcal{S}$ and coded bound $b_1$ is inhabited in any model of $\mathsf{RCA}_0$. -/
theorem banachTree_inf {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0 M 𝒮) {f₀ f₁ b₁ : M → M}
    (hf₀ : IsCodedFun M 𝒮 f₀) (hf₁ : IsCodedFun M 𝒮 f₁) (hb₁ : IsCodedFun M 𝒮 b₁)
    (hr₀ : Set.range f₀ ∈ 𝒮) (hr₁ : Set.range f₁ ∈ 𝒮)
    (hf₀_inj : Function.Injective f₀) (hf₁_inj : Function.Injective f₁) (N : M) :
    ∃ c < ExpArith.exp2 N, IsBanachPrefix f₀ f₁ b₁ N c := by
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  let G₀ := {p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)}
  let G₁ := {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)}
  let B₁ := {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}
  have hS : ∀ j : Fin 5, (![G₀, G₁, Set.range f₀, Set.range f₁, B₁] j) ∈ 𝒮 := by
    intro j; fin_cases j <;> assumption
  obtain ⟨B, hB⟩ := exists_banachBounds hRCA hf₀ hf₁ hb₁ N
  let reach3 : L2Formula 4 5 := banachReachIIF.renameVars
    (map₃ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
  let colorF : L2Formula 4 5 :=
    (L2Formula.and (.eq (fv 3) .zero) reach3.not).or (.and (.eq (fv 3) .one) reach3)
  have hcolor_ev : ∀ m val : M,
      colorF.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m) val)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] ↔
      (val = 0 ∧ ¬ banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
          ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]) ∨
      (val = 1 ∧ banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
          ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]) := by
    intro m val
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m) val ∘
        map₃ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) =
        Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m := by
      ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₃_0, map₃_1,
        map₃_2, snoc_mk_lt, snoc_mk_last]
    simp only [colorF, reach3, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq,
      L2Formula.holds_not, L2Formula.holds_renameVars, L2Term.eval_zero, L2Term.eval_one, eval_fv,
      hvec]
    simp (discharger := omega) only [snoc_mk_last]
  obtain ⟨c, hc, hsat⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 colorF
    (.or (.and (.eq _ _) (isSigma0_banachReachIIF.renameVars _).not)
      (.and (.eq _ _) (isSigma0_banachReachIIF.renameVars _)))
    (Fin.snoc (Fin.snoc Fin.elim0 N) B) ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] hS (1 : M) N
    fun m _ ↦ by
      classical
      by_cases hr : banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
          ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]
      · exact ⟨1, by rw [ExpArith.exp2_one, ← one_add_one_eq_two]; exact ExpArith.lt_add_one 1,
          (hcolor_ev m 1).mpr (Or.inr ⟨rfl, hr⟩)⟩
      · exact ⟨0, ExpArith.exp2_pos 1, (hcolor_ev m 0).mpr (Or.inl ⟨rfl, hr⟩)⟩
  rw [one_mul] at hc
  have hreach_eq : ∀ m < N,
      (ExpArith.seqAt 1 c m = 1 ↔ banachReachIIF.Holds
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]) ∧
      (ExpArith.seqAt 1 c m = 0 ↔ ¬ banachReachIIF.Holds
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]) := fun m hm ↦ by
    rcases (hcolor_ev m _).mp (hsat m hm) with ⟨h0, hnr⟩ | ⟨h1, hr⟩
    · exact ⟨⟨fun h ↦ absurd (h0.symm.trans h) zero_ne_one, fun h ↦ absurd h hnr⟩,
        ⟨fun _ ↦ hnr, fun _ ↦ h0⟩⟩
    · exact ⟨⟨fun _ ↦ hr, fun _ ↦ h1⟩,
        ⟨fun h ↦ absurd (h1.symm.trans h) one_ne_zero, fun h ↦ absurd hr h⟩⟩
  have hstep_reach : ∀ m < N, ∀ n < N, f₁ (f₀ m) = n →
      (banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
          ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] ↔
       banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) n)
          ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]) := fun m hm n hn hfn ↦ by
    rw [holds_banachReachIIF_iff hI0 f₀ f₁ b₁ hB m, holds_banachReachIIF_iff hI0 f₀ f₁ b₁ hB n]
    constructor
    · rintro ⟨k, hk, seq, _, h0, hst, hm_eq⟩
      have hk_lt : k < N := banach_path_lt_length hI0 hf₀_inj hf₁_inj hk hm h0.2 hst hm_eq
      let p := ExpArith.seqPrefix N seq (k + 1)
      have hp_lt := ExpArith.seqPrefix_lt hI0 N seq (k + 1)
      obtain ⟨hseq', hnat, hold⟩ :=
        ExpArith.seqAt_append hI0 hp_lt (lt_trans hn (ExpArith.lt_exp2 N))
      have hbound : p + ExpArith.exp2 (N * (k + 1)) * n < ExpArith.exp2 (N * (N + 1)) :=
        lt_of_lt_of_le hseq' (ExpArith.exp2_mono (mul_le_mul_of_nonneg_left
          (add_le_add (ExpArith.add_one_le_iff.mpr hk_lt) le_rfl) zero_le))
      have heq_prev : ∀ i < k + 1,
          ExpArith.seqAt N (p + ExpArith.exp2 (N * (k + 1)) * n) i = ExpArith.seqAt N seq i :=
        fun i hi ↦ (hold i hi).trans (ExpArith.seqAt_seqPrefix hI0 hi)
      have h0_eq := heq_prev 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one k))
      refine ⟨k + 1, ExpArith.add_one_le_iff.mpr hk_lt,
        p + ExpArith.exp2 (N * (k + 1)) * n, hbound, ⟨h0_eq ▸ h0.1, h0_eq ▸ h0.2⟩, fun i hi ↦ ?_,
        hnat⟩
      rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hilt | rfl
      · rw [heq_prev i (lt_trans hilt (ExpArith.lt_add_one k)),
          heq_prev (i + 1) (ExpArith.lt_add_one_iff.mpr (ExpArith.add_one_le_iff.mpr hilt))]
        exact hst i hilt
      · rw [heq_prev i (ExpArith.lt_add_one i), hnat, hm_eq]; exact ⟨hm, hn, hfn⟩
    · rintro ⟨k, hk, seq, hseq, h0, hst, hn_eq⟩
      rcases eq_or_lt_of_le (zero_le : 0 ≤ k) with rfl | hk_pos
      · obtain ⟨t, _, hft, hno_s⟩ := h0.2
        exact absurd ⟨m, hf₁_inj (hfn.trans (hn_eq ▸ hft).symm)⟩ hno_s
      · obtain ⟨k', hk'⟩ := exists_add_of_le
          (show (1 : M) ≤ k by simpa using ExpArith.add_one_le_iff.mpr hk_pos)
        have hk'eq : k = k' + 1 := by rw [hk', add_comm]
        have hk'lt : k' < k := hk'eq ▸ ExpArith.lt_add_one k'
        exact ⟨k', le_trans (le_of_lt hk'lt) hk, seq, hseq, h0,
          fun i hi ↦ hst i (lt_trans hi hk'lt),
          hf₀_inj (hf₁_inj (by rw [(hst k' hk'lt).2.2, ← hk'eq, hn_eq, hfn]))⟩
  refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
  · intro m hm hno
    rw [(hreach_eq m hm).2, holds_banachReachIIF_iff hI0 f₀ f₁ b₁ hB m]
    rintro ⟨k, _, seq, _, h0, hst, hm_eq⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ k) with rfl | hk_pos
    · obtain ⟨t, _, hft, _⟩ := h0.2; exact hno ⟨t, hm_eq ▸ hft⟩
    · obtain ⟨k', hk'⟩ := exists_add_of_le
        (show (1 : M) ≤ k by simpa using ExpArith.add_one_le_iff.mpr hk_pos)
      have hk'eq : k = k' + 1 := by rw [hk', add_comm]
      exact hno ⟨_, by rw [← hm_eq, hk'eq]; exact (hst k' (hk'eq ▸ ExpArith.lt_add_one k')).2.2⟩
  · intro m hm hii
    rw [(hreach_eq m hm).1, holds_banachReachIIF_iff hI0 f₀ f₁ b₁ hB m]
    have hm_exp : m < ExpArith.exp2 N := lt_trans hm (ExpArith.lt_exp2 N)
    have hmul : N ≤ N * (N + 1) := by
      calc N = N * 1 := (mul_one N).symm
        _ ≤ N * (N + 1) := mul_le_mul_of_nonneg_left le_add_self zero_le
    have hseqAt0 : ExpArith.seqAt N m 0 = m := by
      rw [ExpArith.seqAt_def, mul_zero, ExpArith.exp2_zero,
        (ExpArith.divM_eq_and_modM_eq (q := m) (r := 0) (by simp) zero_lt_one).1]
      exact (ExpArith.divM_eq_and_modM_eq (q := 0) (r := m) (by simp) hm_exp).2
    exact ⟨0, zero_le, m, lt_of_lt_of_le hm_exp (ExpArith.exp2_mono hmul),
      ⟨hseqAt0.symm ▸ hm, hseqAt0.symm ▸ hii⟩, fun i hi ↦ absurd hi (not_lt_of_ge zero_le), hseqAt0⟩
  · intro m hm n hn hm0 hn1 hfn
    have h0' : ¬ banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] := (hreach_eq m hm).2.mp hm0
    have h1' : banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) n)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] := (hreach_eq n hn).1.mp hn1
    exact h0' ((hstep_reach m hm n hn hfn).mpr h1')
  · intro m hm n hn hm0 hn1 hfn
    have h0' : ¬ banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) m)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] := (hreach_eq m hm).2.mp hm0
    have h1' : banachReachIIF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) B) n)
        ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] := (hreach_eq n hn).1.mp hn1
    exact h0' ((hstep_reach n hn m hm hfn).mp h1')

/-- Forward direction of Hirst's second-order Bounded Countable Banach equivalence: every model
of $\mathsf{WKL}_0$ satisfies `ModelsBoundedCountableBanach`. -/
theorem modelsBoundedCountableBanach_of_modelsWKL0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hWKL : ModelsWKL0 M 𝒮) : ModelsBoundedCountableBanach M 𝒮 := by
  classical
  have hRCA : ModelsRCA0 M 𝒮 := hWKL.1
  have hI0 : ModelsISigma 0 M 𝒮 := hRCA.1.1
  intro f₀ f₁ hf₀ hf₁ hf₀_inj hf₁_inj hr₀ hr₁
  obtain ⟨b₁, hb₁, hbd₁⟩ := exists_isRangeBound_of_range_mem hRCA.1 hf₁ hr₁
  let G₀ := {p : M | ∃ x : M, p = ExpArith.mPair x (f₀ x)}
  let G₁ := {p : M | ∃ x : M, p = ExpArith.mPair x (f₁ x)}
  let B₁ := {p : M | ∃ x : M, p = ExpArith.mPair x (b₁ x)}
  have hS : ∀ j : Fin 5, (![G₀, G₁, Set.range f₀, Set.range f₁, B₁] j) ∈ 𝒮 := by
    intro j; fin_cases j <;> assumption
  let bodyS : L2Formula 2 5 := L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
    (.and (ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0)) (.and (L2Formula.lt (fv 3) (.exp2 (fv 2)))
      (.and (banachBoundsF.renameVars (map₂ ⟨2, by omega⟩ ⟨1, by omega⟩))
        (banachCondF.renameVars (map₃ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩))))))
  let treeS : L2Formula 1 5 := bodyS.ex
  let treeP : L2Formula 1 5 := (L2Formula.and
    (L2Formula.bdExLe (fv 0) (L2Formula.bdExLe (fv 0)
      (.and (ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0)) (L2Formula.lt (fv 3) (.exp2 (fv 2))))))
    (L2Formula.bdAllLe (fv 0) (L2Formula.bdAllLe (fv 0)
      (.imp (ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0))
        (.imp (banachBoundsF.renameVars (map₂ ⟨2, by omega⟩ ⟨1, by omega⟩))
          (banachCondF.renameVars (map₃ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩))))))).all
  have hvecB (p B N c : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) B) N) c ∘
      map₂ ⟨2, by omega⟩ ⟨1, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 N) B := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
      snoc_mk_lt, snoc_mk_last]
  have hvecC (p B N c : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) B) N) c ∘
      map₃ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩) =
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 N) c) B := by
    ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₃_0, map₃_1,
      map₃_2, snoc_mk_lt, snoc_mk_last]
  have htreeS_ev : ∀ p : M, treeS.Holds (Fin.snoc Fin.elim0 p)
      ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] ↔
      IsCodedSeqM (2 : M) 1 p ∧ IsBanachPrefix f₀ f₁ b₁ (ExpArith.mUnpair1 p)
        (ExpArith.mUnpair2 p) := fun p ↦ by
    simp only [treeS, bodyS, L2Formula.holds_ex, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_lt, L2Formula.holds_renameVars,
      L2Term.eval_exp2, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    simp only [hvecB, hvecC]
    constructor
    · rintro ⟨B, N, _, c, _, hmp, hclt, hB, hC⟩
      refine ⟨?_, ?_⟩
      · rw [isCodedSeqM_iff, one_mul, ← hmp, ExpArith.mUnpair1_mPair hI0,
          ExpArith.mUnpair2_mPair hI0]
        exact ⟨hclt, fun i _ ↦ by
          rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 1 c i⟩
      · rw [← hmp, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
        exact (holds_banachCondF_iff hI0 f₀ f₁ b₁ hB).mp hC
    · rintro ⟨hseq, hpre⟩
      rw [isCodedSeqM_iff, one_mul] at hseq
      obtain ⟨B, hB⟩ := exists_banachBounds hRCA hf₀ hf₁ hb₁ (ExpArith.mUnpair1 p)
      exact ⟨B, ExpArith.mUnpair1 p, mUnpair1_le' hI0 p, ExpArith.mUnpair2 p, mUnpair2_le' hI0 p,
        ExpArith.mPair_mUnpair hI0 p, hseq.1, hB,
        (holds_banachCondF_iff hI0 f₀ f₁ b₁ hB).mpr hpre⟩
  have htreeP_ev : ∀ p : M, treeP.Holds (Fin.snoc Fin.elim0 p)
      ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] ↔
      treeS.Holds (Fin.snoc Fin.elim0 p) ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] := fun p ↦ by
    rw [htreeS_ev]
    simp only [treeP, L2Formula.holds_all, L2Formula.holds_and, L2Formula.holds_bdExLe,
      L2Formula.holds_bdAllLe, L2Formula.holds_imp, ExpArith.holds_mPairEqFormula_iff hI0,
      L2Formula.holds_lt, L2Formula.holds_renameVars, L2Term.eval_exp2, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    simp only [hvecB, hvecC]
    constructor
    · intro hall
      obtain ⟨B, hB⟩ := exists_banachBounds hRCA hf₀ hf₁ hb₁ (ExpArith.mUnpair1 p)
      obtain ⟨⟨N, _, c, _, hmp, hclt⟩, himp⟩ := hall B
      refine ⟨?_, ?_⟩
      · rw [isCodedSeqM_iff, one_mul, ← hmp, ExpArith.mUnpair1_mPair hI0,
          ExpArith.mUnpair2_mPair hI0]
        exact ⟨hclt, fun i _ ↦ by
          rw [← ExpArith.exp2_one (M := M)]; exact ExpArith.seqAt_lt hI0 1 c i⟩
      · exact (holds_banachCondF_iff hI0 f₀ f₁ b₁ hB).mp (himp (ExpArith.mUnpair1 p)
          (mUnpair1_le' hI0 p) (ExpArith.mUnpair2 p) (mUnpair2_le' hI0 p)
          (ExpArith.mPair_mUnpair hI0 p) hB)
    · rintro ⟨hseq, hpre⟩ B
      rw [isCodedSeqM_iff, one_mul] at hseq
      refine ⟨⟨ExpArith.mUnpair1 p, mUnpair1_le' hI0 p, ExpArith.mUnpair2 p, mUnpair2_le' hI0 p,
        ExpArith.mPair_mUnpair hI0 p, hseq.1⟩, fun N _ c _ hmp hB ↦ ?_⟩
      obtain rfl : N = ExpArith.mUnpair1 p := by rw [← hmp, ExpArith.mUnpair1_mPair hI0]
      obtain rfl : c = ExpArith.mUnpair2 p := by rw [← hmp, ExpArith.mUnpair2_mPair hI0]
      exact (holds_banachCondF_iff hI0 f₀ f₁ b₁ hB).mpr hpre
  let T := {p : M | treeS.Holds (Fin.snoc Fin.elim0 p) ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]}
  have hT_mem : T ∈ 𝒮 := hRCA.1.2 treeS treeP
    (.ex_isSigma0 (.bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (.and (.lt _ _) (.and (isSigma0_banachBoundsF.renameVars _)
        (isSigma0_banachCondF.renameVars _)))))))
    (.all_isSigma0 (.and (.bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (.lt _ _))))
      (.bdAllLe _ (.bdAllLe _ (.imp (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (.imp (isSigma0_banachBoundsF.renameVars _) (isSigma0_banachCondF.renameVars _)))))))
    Fin.elim0 ![G₀, G₁, Set.range f₀, Set.range f₁, B₁] hS (fun p ↦ (htreeP_ev p).symm)
  have hT : IsInfPrefixClosedTreeM M 𝒮 2 1 T := by
    refine ⟨hT_mem, fun p hp ↦ ((htreeS_ev p).mp hp).1, fun p₁ p₂ hp₁ hp₂ hpref ↦ ?_, fun N ↦ ?_⟩
    · change treeS.Holds (Fin.snoc Fin.elim0 p₁) ![G₀, G₁, Set.range f₀, Set.range f₁, B₁]
      rw [htreeS_ev]
      obtain ⟨_, hpre₂⟩ := (htreeS_ev p₂).mp hp₂
      rw [isSeqPrefixM_iff] at hpref
      exact ⟨hp₁,
        fun m hm hno ↦ hpref.2 m hm ▸ hpre₂.1 m (lt_of_lt_of_le hm hpref.1) hno,
        fun m hm hii ↦ hpref.2 m hm ▸ hpre₂.2.1 m (lt_of_lt_of_le hm hpref.1) hii,
        fun m hm n hn hm0 hn1 ↦ hpre₂.2.2.1 m (lt_of_lt_of_le hm hpref.1) n
          (lt_of_lt_of_le hn hpref.1) (hpref.2 m hm ▸ hm0) (hpref.2 n hn ▸ hn1),
        fun m hm n hn hm0 hn1 ↦ hpre₂.2.2.2 m (lt_of_lt_of_le hm hpref.1) n
          (lt_of_lt_of_le hn hpref.1) (hpref.2 m hm ▸ hm0) (hpref.2 n hn ▸ hn1)⟩
    · obtain ⟨c, hc, hpre⟩ :=
        banachTree_inf hRCA hf₀ hf₁ hb₁ hr₀ hr₁ hf₀_inj hf₁_inj N
      exact ⟨ExpArith.mPair N c, (htreeS_ev _).mpr ⟨ExpArith.isCodedSeqM_mPair_binary hI0 hc,
        by rwa [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]⟩,
        by rw [ExpArith.mUnpair1_mPair hI0]⟩
  obtain ⟨p, hp_coded, hp_lt, hbranch⟩ := hWKL.2 T hT
  have hp_prefix : ∀ N : M, IsBanachPrefix f₀ f₁ b₁ N (Classical.choose (hbranch N)) ∧
      ∀ i < N, ExpArith.seqAt 1 (Classical.choose (hbranch N)) i = p i := fun N ↦ by
    obtain ⟨_, hseq, hmem⟩ := Classical.choose_spec (hbranch N)
    have hpre := ((htreeS_ev _).mp hmem).2
    rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hpre
    exact ⟨hpre, hseq⟩
  have hp_one_ex : ∀ m : M, p m = 1 → ∃ t : M, f₁ t = m := fun m hpm1 ↦ by
    by_contra hno
    obtain ⟨hpre, hseq⟩ := hp_prefix (m + 1)
    have h0 := hpre.1 m (ExpArith.lt_add_one m) hno
    rw [hseq m (ExpArith.lt_add_one m), hpm1] at h0; exact one_ne_zero h0
  let h : M → M := fun m ↦ if h0 : p m = 0 then f₀ m else Classical.choose
    (hp_one_ex m ((ExpArith.eq_zero_or_one_of_lt_two (hp_lt m)).resolve_left h0))
  have hh_spec : ∀ m n : M, h m = n ↔ (p m = 0 ∧ f₀ m = n) ∨ (p m = 1 ∧ f₁ n = m) := by
    intro m n
    rcases ExpArith.eq_zero_or_one_of_lt_two (hp_lt m) with h0 | h1
    · simp only [h, h0, ↓reduceDIte, true_and, zero_ne_one, false_and, or_false]
    · have hf1_eq : f₁ (h m) = m := by
        simp only [h, h1 ▸ one_ne_zero, ↓reduceDIte]
        exact Classical.choose_spec (hp_one_ex m h1)
      simp only [h1, one_ne_zero, false_and, true_and, false_or]
      exact ⟨fun heq ↦ heq ▸ hf1_eq, fun heq ↦ hf₁_inj (hf1_eq.trans heq.symm)⟩
  let Gp := {q : M | ∃ x : M, q = ExpArith.mPair x (p x)}
  have hh_coded : IsCodedFun M 𝒮 h := hRCA.1.isCodedFun_of_isSigma0
    ((L2Formula.and (ExpArith.mPairMemFormula 0 (fv 0) .zero)
        (ExpArith.mPairMemFormula 1 (fv 0) (fv 1))).or
      (.and (ExpArith.mPairMemFormula 0 (fv 0) .one) (ExpArith.mPairMemFormula 2 (fv 1) (fv 0))))
    (.or (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _))
      (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _)))
    Fin.elim0 ![Gp, G₀, G₁] (fun j ↦ by fin_cases j <;> assumption) h fun m n ↦ by
      have h0' : (![Gp, G₀, G₁] : Fin 3 → Set M) 0 = Gp := rfl
      have h1' : (![Gp, G₀, G₁] : Fin 3 → Set M) 1 = G₀ := rfl
      have h2' : (![Gp, G₀, G₁] : Fin 3 → Set M) 2 = G₁ := rfl
      simp only [L2Formula.holds_or, L2Formula.holds_and, ExpArith.holds_mPairMemFormula_iff hI0,
        L2Term.eval_zero, L2Term.eval_one, eval_fv]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      rw [h0', h1', h2']; simp only [Gp, G₀, G₁, mPair_graph_iff hI0]; exact (hh_spec m n).symm
  refine ⟨h, hh_coded, ⟨fun m n hmn ↦ ?_, fun t ↦ ?_⟩, fun m n hmn ↦ ?_⟩
  · obtain ⟨hpre, hseq⟩ := hp_prefix (m + n + 1)
    have hm_lt : m < m + n + 1 := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
    have hn_lt : n < m + n + 1 := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
    rcases (hh_spec m (h n)).mp hmn with ⟨hm0, hf0m⟩ | ⟨hm1, hf1m⟩
    · rcases (hh_spec n (h n)).mp rfl with ⟨hn0, hf0n⟩ | ⟨hn1, hf1n⟩
      · exact hf₀_inj (hf0m.trans hf0n.symm)
      · rw [← hseq m hm_lt] at hm0; rw [← hseq n hn_lt] at hn1
        exact absurd (by rw [hf0m, hf1n]) (hpre.2.2.1 m hm_lt n hn_lt hm0 hn1)
    · rcases (hh_spec n (h n)).mp rfl with ⟨hn0, hf0n⟩ | ⟨hn1, hf1n⟩
      · rw [← hseq n hn_lt] at hn0; rw [← hseq m hm_lt] at hm1
        exact absurd (by rw [hf0n, hf1m]) (hpre.2.2.1 n hn_lt m hm_lt hn0 hm1)
      · exact hf1m.symm.trans hf1n
  · by_cases hex : t ∈ Set.range f₀
    · obtain ⟨s, hfs⟩ := hex
      rcases ExpArith.eq_zero_or_one_of_lt_two (hp_lt s) with hs0 | hs1
      · exact ⟨s, (hh_spec s t).mpr (Or.inl ⟨hs0, hfs⟩)⟩
      · let n := f₁ t
        obtain ⟨hpre, hseq⟩ := hp_prefix (s + n + 1)
        have hs_lt : s < s + n + 1 := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
        have hn_lt : n < s + n + 1 := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
        have hn1 : p n = 1 := by
          rcases ExpArith.eq_zero_or_one_of_lt_two (hp_lt n) with hn0 | hn1
          · rw [← hseq n hn_lt] at hn0; rw [← hseq s hs_lt] at hs1
            exact absurd (hfs ▸ rfl) (hpre.2.2.2 n hn_lt s hs_lt hn0 hs1)
          · exact hn1
        exact ⟨n, (hh_spec n t).mpr (Or.inr ⟨hn1, rfl⟩)⟩
    · obtain ⟨hpre, hseq⟩ := hp_prefix (f₁ t + 1)
      have hm_lt : f₁ t < f₁ t + 1 := ExpArith.lt_add_one _
      have hm1 : p (f₁ t) = 1 := by
        have h1 := hpre.2.1 (f₁ t) hm_lt ⟨t, le_bound_of_isRangeBound hf₁_inj hbd₁ rfl, rfl, hex⟩
        rwa [hseq (f₁ t) hm_lt] at h1
      exact ⟨f₁ t, (hh_spec (f₁ t) t).mpr (Or.inr ⟨hm1, rfl⟩)⟩
  · rcases (hh_spec m n).mp hmn with ⟨_, hf0⟩ | ⟨_, hf1⟩; exacts [Or.inl hf0, Or.inr hf1]

end WKL0ToBoundedBanach

end Papers.arxiv_2303_05355
