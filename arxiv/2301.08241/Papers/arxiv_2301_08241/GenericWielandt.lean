module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v1), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.Basic
public import Papers.arxiv_2301_08241.ZariskiMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generic Quantum Wielandt's Inequality

This module formalizes Section 4 (Theorem 1, `gen.Paz`) of Yifan Jia and Ángela Capel,
*A generic quantum Wielandt's inequality* (`arXiv:2301.08241v1`), proved completely under standard
Lean axioms:

- `wordVecMatrix`, `wordSpan_eq_top_of_wordVecMatrix_det_ne_zero`,
  `wieLength_le_of_wordVecMatrix_det_ne_zero`: vectorization of `n ^ 2` length-`L` matrix words
  into an `n ^ 2 × n ^ 2` matrix whose nonvanishing determinant guarantees linear independence and
  full span of `Matrix (Fin n) (Fin n) ℂ`.
- `symGenMatrix`, `symWordProd`, `wordVecDetPoly`, `aeval_wordVecDetPoly`: symbolic multivariate
  determinant polynomial in `MvPolynomial (Fin g × Fin n × Fin n) ℂ` evaluating to
  `(wordVecMatrix A words).det`.
- `exists_words_wordVecDetPoly_ne_zero`: explicit construction of `n ^ 2` sweeping words of length
  `2 * Nat.clog g n` on a rooted `g`-ary heap tree (`2 ≤ g`, `1 ≤ n`) for which the specialized
  determinant polynomial has positive integer coefficient on its unique target monomial and is
  therefore nonzero.
- `exists_wordSpan_eq_top_two_mul_clog`, `generic_quantum_wielandt`,
  `generic_quantum_wielandt_clog_real`: existence of a `g`-tuple spanning `Matrix (Fin n) (Fin n) ℂ`
  at word length `2 * Nat.clog g n` and Lebesgue nullity of the exceptional set where
  `¬ IsWieGeneratingSystem A ∨ 2 * Nat.clog g n < wieLength A` (equivalently with
  `⌈Real.logb g n⌉₊`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

section WordVectorization

/-- The `n ^ 2 × n ^ 2` word-vectorization matrix whose `((i, j), p)` entry is the `(i, j)` entry
of the matrix product `wordProd A (words p)`. -/
def wordVecMatrix {g n L : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (words : (Fin n × Fin n) → (Fin L → Fin g)) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun ij p ↦ (wordProd A (words p)) ij.1 ij.2

@[simp]
theorem wordVecMatrix_apply {g n L : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (words : (Fin n × Fin n) → (Fin L → Fin g)) (ij p : Fin n × Fin n) :
    wordVecMatrix A words ij p = (wordProd A (words p)) ij.1 ij.2 := rfl

/-- If `(wordVecMatrix A words).det ≠ 0`, then the `n ^ 2` matrix products `wordProd A (words p)`
are `ℂ`-linearly independent in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem linearIndependent_wordProd_of_wordVecMatrix_det_ne_zero {g n L : ℕ}
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {words : (Fin n × Fin n) → (Fin L → Fin g)}
    (hdet : (wordVecMatrix A words).det ≠ 0) :
    LinearIndependent ℂ (fun p : Fin n × Fin n ↦ wordProd A (words p)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : (wordVecMatrix A words).mulVec c = 0 := by
    ext ⟨i, j⟩; have hij := congr_fun (congr_fun hc i) j
    simpa [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, mul_comm] using hij
  have hu : IsUnit (wordVecMatrix A words) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hinv : (↑hu.unit⁻¹ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * wordVecMatrix A words = 1 :=
    Units.inv_mul hu.unit
  have h0 := congr_arg ((↑hu.unit⁻¹ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ).mulVec) hmul
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  exact fun p ↦ congr_fun h0 p

/-- If `(wordVecMatrix A words).det ≠ 0`, then `wordSpan A L = ⊤`. -/
theorem wordSpan_eq_top_of_wordVecMatrix_det_ne_zero {g n L : ℕ}
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {words : (Fin n × Fin n) → (Fin L → Fin g)}
    (hdet : (wordVecMatrix A words).det ≠ 0) : wordSpan A L = ⊤ := by
  have hli := linearIndependent_wordProd_of_wordVecMatrix_det_ne_zero hdet
  have hspan : Submodule.span ℂ (Set.range (fun p : Fin n × Fin n ↦ wordProd A (words p))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  refine top_unique ?_; rw [← hspan, wordSpan_def]
  exact Submodule.span_mono fun _ ⟨p, hp⟩ ↦ ⟨words p, hp⟩

/-- If `(wordVecMatrix A words).det ≠ 0`, then `A` is a Wie-generating system. -/
theorem isWieGeneratingSystem_of_wordVecMatrix_det_ne_zero {g n L : ℕ}
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {words : (Fin n × Fin n) → (Fin L → Fin g)}
    (hdet : (wordVecMatrix A words).det ≠ 0) :
    IsWieGeneratingSystem A := ⟨L, wordSpan_eq_top_of_wordVecMatrix_det_ne_zero hdet⟩

/-- If `(wordVecMatrix A words).det ≠ 0`, then `wieLength A ≤ L`. -/
theorem wieLength_le_of_wordVecMatrix_det_ne_zero {g n L : ℕ}
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} {words : (Fin n × Fin n) → (Fin L → Fin g)}
    (hdet : (wordVecMatrix A words).det ≠ 0) :
    wieLength A ≤ L :=
  wieLength_le_of_wordSpan_eq_top (wordSpan_eq_top_of_wordVecMatrix_det_ne_zero hdet)

/-- The `r`-th symbolic `n × n` generator matrix over `MvPolynomial (Fin g × Fin n × Fin n) ℂ`. -/
def symGenMatrix (g n : ℕ) (r : Fin g) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin g × Fin n × Fin n) ℂ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (r, i, j)

/-- The symbolic product of a length-`L` word `w : Fin L → Fin g`. -/
def symWordProd {g n L : ℕ} (w : Fin L → Fin g) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin g × Fin n × Fin n) ℂ) :=
  (List.ofFn (fun t : Fin L ↦ symGenMatrix g n (w t))).prod

/-- The multivariate determinant polynomial of the word-vectorization matrix for `words`. -/
def wordVecDetPoly {g n L : ℕ} (words : (Fin n × Fin n) → (Fin L → Fin g)) :
    MvPolynomial (Fin g × Fin n × Fin n) ℂ :=
  (Matrix.of fun (ij : Fin n × Fin n) (p : Fin n × Fin n) ↦
    (symWordProd (words p)) ij.1 ij.2).det

private lemma map_symWordProd {g n L : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (w : Fin L → Fin g) :
    (symWordProd w).map (MvPolynomial.aeval (matrixTupleCoordEquiv g n A)) = wordProd A w := by
  let φ : MvPolynomial (Fin g × Fin n × Fin n) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (matrixTupleCoordEquiv g n A)
  change (symWordProd w).map φ = wordProd A w
  induction L with
  | zero =>
    simp only [symWordProd, wordProd_def, List.ofFn_zero, List.prod_nil]
    ext i j; simp [Matrix.one_apply]
  | succ L ih =>
    simp only [symWordProd, wordProd_def, List.ofFn_succ, List.prod_cons]
    have hmul : ∀ M N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g × Fin n × Fin n) ℂ),
        (M * N).map φ = M.map φ * N.map φ := fun M N ↦ by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hih := ih (fun t ↦ w t.succ); simp only [symWordProd, wordProd_def] at hih
    rw [hmul, hih]; congr 1; ext i j; simp [φ, symGenMatrix]

/-- Evaluating `wordVecDetPoly words` at `matrixTupleCoordEquiv g n A` yields
`(wordVecMatrix A words).det`. -/
theorem aeval_wordVecDetPoly {g n L : ℕ} (words : (Fin n × Fin n) → (Fin L → Fin g))
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.aeval (matrixTupleCoordEquiv g n A) (wordVecDetPoly words) =
      (wordVecMatrix A words).det := by
  let φ : MvPolynomial (Fin g × Fin n × Fin n) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (matrixTupleCoordEquiv g n A)
  change φ (wordVecDetPoly words) = (wordVecMatrix A words).det
  unfold wordVecDetPoly; rw [AlgHom.map_det]; congr 1; ext ij p
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, wordVecMatrix_apply]
  exact congr_fun (congr_fun (map_symWordProd A (words p)) ij.1) ij.2

end WordVectorization

section SweepingWords

private def divFin {n : ℕ} (x : Fin n) (d : ℕ) : Fin n :=
  ⟨x.1 / d, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.2⟩
private def heapDownWord (g n k : ℕ) (hg : 0 < g) (v : Fin n) (t : Fin k) : Fin g :=
  ⟨(v.1 / g ^ (k - 1 - t.1)) % g, Nat.mod_lt _ hg⟩
private def heapUpWord (g n k : ℕ) (hg : 0 < g) (u : Fin n) (t : Fin k) : Fin g :=
  ⟨(u.1 / g ^ t.1) % g, Nat.mod_lt _ hg⟩
private def heapWords (g n k : ℕ) (hg : 0 < g) (p : Fin n × Fin n) : Fin (k + k) → Fin g :=
  Fin.append (heapUpWord g n k hg p.1) (heapDownWord g n k hg p.2)

private lemma heapWords_val (g n k : ℕ) (hg : 0 < g) (p : Fin n × Fin n) (t : Fin (k + k)) :
    (heapWords g n k hg p t).1 =
      if t.1 < k then (p.1.1 / g ^ t.1) % g else (p.2.1 / g ^ (k + k - 1 - t.1)) % g := by
  split_ifs with h
  · have ht : t = Fin.castAdd k ⟨t.1, h⟩ := rfl
    have h1 : (heapWords g n k hg p (Fin.castAdd k ⟨t.1, h⟩)).1 = (p.1.1 / g ^ t.1) % g := by
      dsimp only [heapWords]; rw [Fin.append_left]; rfl
    rw [← h1, ← ht]
  · have ht : t = Fin.natAdd k ⟨t.1 - k, by omega⟩ := by ext; dsimp [Fin.natAdd]; omega
    have h1 : (heapWords g n k hg p (Fin.natAdd k ⟨t.1 - k, by omega⟩)).1 =
        (p.2.1 / g ^ (k - 1 - (t.1 - k))) % g := by
      dsimp only [heapWords]; rw [Fin.append_right]; rfl
    have hval : (heapWords g n k hg p t).1 = (p.2.1 / g ^ (k - 1 - (t.1 - k))) % g := by
      rw [← h1]; exact congr_arg (fun s ↦ (heapWords g n k hg p s).1) ht
    rw [hval, show k - 1 - (t.1 - k) = k + k - 1 - t.1 by omega]

private lemma heapDownWord_foldl (g n k : ℕ) (hg : 0 < g) (hk : n ≤ g ^ k) (v : Fin n) :
    ∀ m (_hm : m ≤ k),
      Fin.foldl m (fun acc (t : Fin m) ↦ g * acc + (v.1 / g ^ (k - 1 - t.1)) % g) 0 =
        v.1 / g ^ (k - m)
  | 0, _ => by
    simp only [Fin.foldl_zero, Nat.sub_zero]
    exact (Nat.div_eq_of_lt (lt_of_lt_of_le v.2 hk)).symm
  | m + 1, hm => by
    rw [Fin.foldl_succ_last]; have ih := heapDownWord_foldl g n k hg hk v m (by omega)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show k - m = (k - 1 - m) + 1 by omega, show k - (m + 1) = k - 1 - m by omega,
      pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod (v.1 / g ^ (k - 1 - m)) g

private lemma heapDownWord_injective (g n k : ℕ) (hg : 0 < g) (hk : n ≤ g ^ k) :
    Function.Injective (heapDownWord g n k hg) := by
  intro u v huv; have h1 := heapDownWord_foldl g n k hg hk u k le_rfl
  have h2 := heapDownWord_foldl g n k hg hk v k le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at h1 h2
  ext; rw [← h1, ← h2]; congr 1; funext acc t
  have ht : (heapDownWord g n k hg u t).1 = (heapDownWord g n k hg v t).1 :=
    congr_arg Fin.val (congr_fun huv t)
  dsimp [heapDownWord] at ht; rw [ht]

private lemma heapWords_injective (g n k : ℕ) (hg : 0 < g) (hk : n ≤ g ^ k) :
    Function.Injective (heapWords g n k hg) := by
  intro p q hpq
  have hdown : heapDownWord g n k hg p.2 = heapDownWord g n k hg q.2 := by
    ext t; have h := congr_arg Fin.val (congr_fun hpq (Fin.natAdd k t))
    dsimp only [heapWords] at h; rw [Fin.append_right, Fin.append_right] at h; exact h
  have hup : heapDownWord g n k hg p.1 = heapDownWord g n k hg q.1 := by
    ext t; have h := congr_arg Fin.val (congr_fun hpq (Fin.castAdd k (Fin.rev t)))
    dsimp only [heapWords] at h; rw [Fin.append_left, Fin.append_left] at h
    dsimp [heapUpWord, heapDownWord, Fin.rev] at h ⊢
    rw [show k - (t.1 + 1) = k - 1 - t.1 by omega] at h; exact h
  exact Prod.ext (heapDownWord_injective g n k hg hk hup) (heapDownWord_injective g n k hg hk hdown)

private def edgeDown (g n : ℕ) (c : Fin g) (i j v : Fin n) : Prop :=
  (v.1 = 0 ∧ c.1 = 0 ∧ i.1 = 0 ∧ j.1 = 0) ∨ (1 ≤ v.1 ∧ i = v ∧ j.1 = v.1 / g ∧ c.1 = v.1 % g)
private def edgeUp (g n : ℕ) (c : Fin g) (i j u : Fin n) : Prop :=
  (u.1 = 0 ∧ c.1 = 0 ∧ i.1 = 0 ∧ j.1 = 0) ∨ (1 ≤ u.1 ∧ j = u ∧ i.1 = u.1 / g ∧ c.1 = u.1 % g)
private def validStep (g n : ℕ) (c : Fin g) (i j : Fin n) : Fin n ⊕ Fin n → Prop
  | Sum.inl v => edgeDown g n c i j v
  | Sum.inr u => edgeUp g n c i j u
private def subVar (g n : ℕ) (c : Fin g) (i j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℂ := by
  classical exact (∑ v : Fin n, if edgeDown g n c i j v then MvPolynomial.X (Sum.inl v) else 0) +
    (∑ u : Fin n, if edgeUp g n c i j u then MvPolynomial.X (Sum.inr u) else 0)
private abbrev Walk (g n k : ℕ) (hg : 0 < g) (p q : Fin n × Fin n) : Type :=
  { w : (Fin (k + k + 1) → Fin n) × (Fin (k + k) → Fin n ⊕ Fin n) //
    w.1 0 = p.1 ∧ w.1 (Fin.last (k + k)) = p.2 ∧
      ∀ t : Fin (k + k),
        validStep g n (heapWords g n k hg q t) (w.1 t.castSucc) (w.1 t.succ) (w.2 t) }
private lemma walk_step_spec {g n k : ℕ} {hg : 0 < g} {p q : Fin n × Fin n}
    (W : Walk g n k hg p q) (m : ℕ) (hm : m < k + k) :
    validStep g n (heapWords g n k hg q ⟨m, hm⟩)
      (W.1.1 ⟨m, by omega⟩) (W.1.1 ⟨m + 1, by omega⟩) (W.1.2 ⟨m, hm⟩) := W.2.2.2 ⟨m, hm⟩
private def walkDeg {n L : ℕ} (γ : Fin L → Fin n ⊕ Fin n) : (Fin n ⊕ Fin n) →₀ ℕ :=
  ∑ t : Fin L, Finsupp.single (γ t) 1
private lemma walkDeg_apply {n L : ℕ} (γ : Fin L → Fin n ⊕ Fin n) (s : Fin n ⊕ Fin n) :
    walkDeg γ s = ∑ t : Fin L, if γ t = s then 1 else 0 := by simp [walkDeg, Finsupp.single_apply]

private lemma walkDeg_ge_two_of_ne {n L : ℕ} (γ : Fin L → Fin n ⊕ Fin n) (s : Fin n ⊕ Fin n)
    {t₁ t₂ : Fin L} (hne : t₁ ≠ t₂) (h1 : γ t₁ = s) (h2 : γ t₂ = s) : 2 ≤ walkDeg γ s := by
  classical simp only [walkDeg_apply]
  have hs : (∑ t ∈ ({t₁, t₂} : Finset (Fin L)), if γ t = s then 1 else 0) ≤
      ∑ t : Fin L, if γ t = s then 1 else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne] at hs; simp only [h1, h2, ↓reduceIte] at hs; omega

private lemma walkDeg_pos_of_eq {n L : ℕ} (γ : Fin L → Fin n ⊕ Fin n) (s : Fin n ⊕ Fin n)
    {t : Fin L} (h : γ t = s) : 1 ≤ walkDeg γ s := by
  classical simp only [walkDeg_apply]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t, Finset.mem_univ t, by simp [h]⟩

private lemma specialized_entry_eq_sum_walks (g n k : ℕ) (hg : 0 < g) (q : Fin n × Fin n) :
    ∀ (m offset : ℕ) (hm : m + offset ≤ k + k) (a b : Fin n),
      (((List.ofFn (fun t : Fin m ↦
        symGenMatrix g n (heapWords g n k hg q ⟨t.1 + offset, by omega⟩))).prod).map
        (MvPolynomial.aeval fun x : Fin g × Fin n × Fin n ↦ subVar g n x.1 x.2.1 x.2.2)) a b =
        ∑ z : Fin (m + 1) → Fin n, ∑ γ : Fin m → Fin n ⊕ Fin n,
          by { classical
               exact if z 0 = a ∧ z (Fin.last m) = b ∧
                 ∀ t : Fin m, validStep g n (heapWords g n k hg q ⟨t.1 + offset, by omega⟩)
                   (z t.castSucc) (z t.succ) (γ t)
               then MvPolynomial.monomial (walkDeg γ) (1 : ℂ) else 0 } := by
  classical
  let φ : MvPolynomial (Fin g × Fin n × Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval fun x : Fin g × Fin n × Fin n ↦ subVar g n x.1 x.2.1 x.2.2
  intro m; induction m with
  | zero =>
    intro offset hm a b
    simp only [List.ofFn_zero, List.prod_nil, Fin.last_zero, IsEmpty.forall_iff,
      and_true, walkDeg, Finset.univ_eq_empty, Finset.sum_empty, MvPolynomial.monomial_zero']
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single (fun _ ↦ a)]
      · simp
      · intro z _ hz
        simp [show z 0 ≠ a from fun h ↦ hz (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]; · simp [hab]
      · intro z _
        simp only [Finset.univ_unique, MvPolynomial.C_1, Finset.sum_ite_irrel, Finset.sum_const,
          Finset.card_singleton, one_smul, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro h1 h2; exact hab (h1.symm.trans h2)
  | succ m ih =>
    intro offset hm a b; rw [List.ofFn_succ, List.prod_cons]
    have hmul : ∀ M N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g × Fin n × Fin n) ℂ),
        (M * N).map φ = M.map φ * N.map φ := fun M N ↦ by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    change (((symGenMatrix g n (heapWords g n k hg q ⟨0 + offset, by omega⟩)) *
      (List.ofFn fun t : Fin m ↦
        symGenMatrix g n (heapWords g n k hg q ⟨(t.1 + 1) + offset, by omega⟩)).prod).map
        φ) a b = _
    rw [hmul, Matrix.mul_apply]
    have hhead : ∀ x : Fin n,
        ((symGenMatrix g n (heapWords g n k hg q ⟨0 + offset, by omega⟩)).map φ) a x =
        ∑ s : Fin n ⊕ Fin n,
          if validStep g n (heapWords g n k hg q ⟨0 + offset, by omega⟩) a x s then
            MvPolynomial.X s else 0 := fun x ↦ by
      simp only [Matrix.map_apply, symGenMatrix, Matrix.of_apply, φ, MvPolynomial.aeval_X,
        subVar, Fintype.sum_sum_type, validStep]
      rfl
    have htail := ih (offset + 1) (by omega)
    have hmul_sum : (∑ x : Fin n,
        ((symGenMatrix g n (heapWords g n k hg q ⟨0 + offset, by omega⟩)).map φ) a x *
        (((List.ofFn fun t : Fin m ↦
          symGenMatrix g n (heapWords g n k hg q ⟨(t.1 + 1) + offset, by omega⟩)).prod).map
            φ) x b) =
        ∑ x : Fin n,
          (∑ s : Fin n ⊕ Fin n,
            if validStep g n (heapWords g n k hg q ⟨0 + offset, by omega⟩) a x s then
              MvPolynomial.X s else 0) *
          (∑ z : Fin (m + 1) → Fin n, ∑ γ : Fin m → Fin n ⊕ Fin n,
            if z 0 = x ∧ z (Fin.last m) = b ∧
              ∀ t : Fin m, validStep g n (heapWords g n k hg q ⟨t.1 + (offset + 1), by omega⟩)
                (z t.castSucc) (z t.succ) (γ t)
            then MvPolynomial.monomial (walkDeg γ) (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hidx : (fun t : Fin m ↦
            symGenMatrix g n (heapWords g n k hg q ⟨(t.1 + 1) + offset, by omega⟩)) =
            (fun t : Fin m ↦
              symGenMatrix g n (heapWords g n k hg q ⟨t.1 + (offset + 1), by omega⟩)) := by
          funext t; congr 2; ext; dsimp; omega
        rw [hidx]; exact congr_arg₂ (· * ·) (hhead x) (htail x b)
    rw [hmul_sum, Finset.sum_comm]
    simp_rw [fun f : (Fin (m + 2) → Fin n) → MvPolynomial (Fin n ⊕ Fin n) ℂ ↦
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin n)) f).symm.trans
        (Fintype.sum_prod_type _),
      fun f : (Fin (m + 1) → Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) ℂ ↦
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin n ⊕ Fin n)) f).symm.trans
        (Fintype.sum_prod_type _)]
    have sum_comm_poly : ∀ {α β : Type} [Fintype α] [Fintype β]
        (f : α → β → MvPolynomial (Fin n ⊕ Fin n) ℂ),
        (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
      fun _ ↦ Finset.sum_comm
    conv_rhs => arg 2; ext s; rw [sum_comm_poly]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [sum_comm_poly]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_lhs => rw [sum_comm_poly]
    conv_rhs =>
      rw [sum_comm_poly]
      arg 2; ext γ'; rw [sum_comm_poly]
    conv_rhs => rw [sum_comm_poly]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    conv_lhs => rw [sum_comm_poly]
    refine Finset.sum_congr rfl fun γ' _ ↦ ?_
    rw [Finset.sum_eq_single (z' 0) (fun x _ hxz ↦ by simp [Ne.symm hxz])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single a (fun y _ hya ↦ by
        simp only [Fin.consEquiv_apply, Fin.cons_zero, hya, false_and, ↓reduceIte])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hP_eq : validStep g n (heapWords g n k hg q ⟨0 + offset, by omega⟩) a (z' 0) s =
        validStep g n (heapWords g n k hg q ⟨(0 : Fin (m + 1)).1 + offset, by omega⟩)
          ((Fin.cons a z' : Fin (m + 2) → Fin n) (0 : Fin (m + 1)).castSucc)
          ((Fin.cons a z' : Fin (m + 2) → Fin n) (0 : Fin (m + 1)).succ)
          s := rfl
    have hQ1 : (Fin.cons a z' : Fin (m + 2) → Fin n) (Fin.last (m + 1)) = z' (Fin.last m) := rfl
    have hQ2 : (∀ t : Fin m, validStep g n (heapWords g n k hg q ⟨t.1 + (offset + 1), by omega⟩)
          (z' t.castSucc) (z' t.succ) (γ' t)) ↔
        (∀ t : Fin m, validStep g n (heapWords g n k hg q ⟨t.succ.1 + offset, by omega⟩)
          ((Fin.cons a z' : Fin (m + 2) → Fin n) t.succ.castSucc)
          ((Fin.cons a z' : Fin (m + 2) → Fin n) t.succ.succ)
          ((Fin.cons s γ' : Fin (m + 1) → Fin n ⊕ Fin n) t.succ)) := by
      refine forall_congr' fun t ↦ ?_
      have heq : (⟨t.1 + (offset + 1), by omega⟩ : Fin (k + k)) =
          ⟨t.succ.1 + offset, by omega⟩ := by ext; dsimp; omega
      have h1 : (Fin.cons a z' : Fin (m + 2) → Fin n) t.succ.castSucc = z' t.castSucc := rfl
      have h2 : (Fin.cons a z' : Fin (m + 2) → Fin n) t.succ.succ = z' t.succ := rfl
      have h3 : (Fin.cons s γ' : Fin (m + 1) → Fin n ⊕ Fin n) t.succ = γ' t := rfl
      rw [heq, h1, h2, h3]
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, ← hP_eq, hQ1]
    set P := validStep g n (heapWords g n k hg q ⟨0 + offset, by omega⟩) a (z' 0) s
    set Q := z' (Fin.last m) = b ∧
      ∀ t : Fin m, validStep g n (heapWords g n k hg q ⟨t.1 + (offset + 1), by omega⟩)
        (z' t.castSucc) (z' t.succ) (γ' t)
    by_cases hP : P
    · by_cases hQ : Q
      · have hQ_rhs : z' (Fin.last m) = b ∧
            ∀ i : Fin m, validStep g n (heapWords g n k hg q ⟨i.succ.1 + offset, by omega⟩)
              ((Fin.cons a z' : Fin (m + 2) → Fin n) i.succ.castSucc)
              ((Fin.cons a z' : Fin (m + 2) → Fin n) i.succ.succ)
              ((Fin.cons s γ' : Fin (m + 1) → Fin n ⊕ Fin n) i.succ) :=
          ⟨hQ.1, hQ2.mp hQ.2⟩
        simp only [hP, hQ.1, hQ.2, hQ_rhs, true_and, ↓reduceIte]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ ↦ trivial) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ ↦ trivial) h)]
        change MvPolynomial.monomial (Finsupp.single s 1) (1 : ℂ) *
            MvPolynomial.monomial (walkDeg γ') (1 : ℂ) =
          MvPolynomial.monomial (walkDeg (Fin.cons s γ' : Fin (m + 1) → Fin n ⊕ Fin n)) 1
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
        simp only [walkDeg, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      · have hQ_rhs : ¬ (z' (Fin.last m) = b ∧
            ∀ i : Fin m, validStep g n (heapWords g n k hg q ⟨i.succ.1 + offset, by omega⟩)
              ((Fin.cons a z' : Fin (m + 2) → Fin n) i.succ.castSucc)
              ((Fin.cons a z' : Fin (m + 2) → Fin n) i.succ.succ)
              ((Fin.cons s γ' : Fin (m + 1) → Fin n ⊕ Fin n) i.succ)) :=
          fun h ↦ hQ ⟨h.1, hQ2.mpr h.2⟩
        simp only [hP, hQ_rhs, true_and, and_false, ↓reduceIte]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hQ
    · simp only [hP, false_and, and_false, ↓reduceIte]

private def canonZ (g n k : ℕ) (p : Fin n × Fin n) (t : Fin (k + k + 1)) : Fin n :=
  if t.1 ≤ k then divFin p.1 (g ^ t.1) else divFin p.2 (g ^ (k + k - t.1))
private def canonGamma (g n k : ℕ) (p : Fin n × Fin n) (t : Fin (k + k)) : Fin n ⊕ Fin n :=
  if t.1 < k then Sum.inl (divFin p.1 (g ^ t.1)) else Sum.inr (divFin p.2 (g ^ (k + k - 1 - t.1)))

private lemma canon_valid (g n k : ℕ) (hg : 0 < g) (hk1 : 1 ≤ k) (hkn : n ≤ g ^ k)
    (p : Fin n × Fin n) :
    (canonZ g n k p 0 = p.1) ∧ (canonZ g n k p (Fin.last (k + k)) = p.2) ∧
      ∀ t : Fin (k + k), validStep g n (heapWords g n k hg p t)
        (canonZ g n k p t.castSucc) (canonZ g n k p t.succ) (canonGamma g n k p t) := by
  refine ⟨by ext; simp [canonZ, divFin], by
    ext; dsimp [canonZ]; rw [ite_eq_right (by simp; omega)]; simp [divFin], fun t ↦ ?_⟩
  dsimp [canonGamma]; split_ifs with ht
  · have hz0 : (canonZ g n k p t.castSucc).1 = p.1.1 / g ^ t.1 := by
      simp [canonZ, divFin, Nat.le_of_lt ht]
    have hz1 : (canonZ g n k p t.succ).1 = p.1.1 / g ^ (t.1 + 1) := by
      simp [canonZ, divFin, Nat.succ_le_of_lt ht]
    have hdiv : (canonZ g n k p t.succ).1 = (canonZ g n k p t.castSucc).1 / g := by
      rw [hz0, hz1, pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [validStep, edgeDown, heapWords_val, ht, ↓reduceIte, hz0, hdiv, divFin]
    by_cases h0 : p.1.1 / g ^ t.1 = 0
    · left; refine ⟨h0, ?_, h0, ?_⟩ <;> simp [h0]
    · right; exact ⟨by omega, by ext; exact hz0, trivial, trivial⟩
  · have hz1 : (canonZ g n k p t.succ).1 = p.2.1 / g ^ (k + k - 1 - t.1) := by
      dsimp [canonZ]; rw [ite_eq_right (by simp; omega)]; simp only [divFin]; congr 2; omega
    have hz0 : (canonZ g n k p t.castSucc).1 = (canonZ g n k p t.succ).1 / g := by
      rw [hz1]; by_cases htk : t.1 = k
      · dsimp [canonZ]; rw [ite_eq_left (by simp [htk])]
        have h1 : p.1.1 / g ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le p.1.2 hkn)
        have h2 : (p.2.1 / g ^ (k + k - 1 - k)) / g = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show k + k - 1 - k + 1 = k by omega]
          exact Nat.div_eq_of_lt (lt_of_lt_of_le p.2.2 hkn)
        simp [divFin, htk, h1, h2]
      · dsimp [canonZ]; rw [ite_eq_right (by simp; omega)]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; simp only [divFin]; congr 2; omega
    simp only [validStep, edgeUp, heapWords_val, ht, ↓reduceIte, hz1, hz0, divFin]
    by_cases h0 : p.2.1 / g ^ (k + k - 1 - t.1) = 0
    · left; refine ⟨h0, ?_, ?_, h0⟩ <;> simp [h0]
    · right; exact ⟨by omega, by ext; exact hz1, trivial, trivial⟩

private def InSubtree (g n : ℕ) (w x : Fin n) : Prop := ∃ m : ℕ, x.1 / g ^ m = w.1
private lemma inSubtree_self (g n : ℕ) (w : Fin n) : InSubtree g n w w := ⟨0, by simp⟩
private lemma not_inSubtree_of_val_zero (g n : ℕ) {w x : Fin n} (hw : 1 ≤ w.1) (hx : x.1 = 0) :
    ¬ InSubtree g n w x := by rintro ⟨m, hm⟩; rw [hx, Nat.zero_div] at hm; omega

private lemma inSubtree_div_iff (g n : ℕ) (hg : 2 ≤ g) {w y : Fin n} (hw : 1 ≤ w.1) (hy : 1 ≤ y.1) :
    InSubtree g n w (divFin y g) ↔ InSubtree g n w y ∧ y ≠ w := by
  constructor
  · rintro ⟨m, hm⟩; dsimp [divFin] at hm; rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hm
    refine ⟨⟨m + 1, hm⟩, fun hyw ↦ ?_⟩
    subst hyw
    exact Nat.ne_of_lt (Nat.div_lt_self hy (Nat.one_lt_pow (by omega) (by omega))) hm
  · rintro ⟨⟨m, hm⟩, hyw⟩; cases m with
    | zero => simp only [Nat.pow_zero, Nat.div_one] at hm; exact absurd (Fin.ext hm) hyw
    | succ m => refine ⟨m, ?_⟩; dsimp [divFin]; rwa [Nat.div_div_eq_div_mul, ← pow_succ']

private lemma subtree_step_flow (g n : ℕ) (hg : 2 ≤ g) {w : Fin n} (hw : 1 ≤ w.1)
    {c : Fin g} {i j : Fin n} {s : Fin n ⊕ Fin n} (hs : validStep g n c i j s) :
    (by classical exact (if InSubtree g n w j then (1 : ℤ) else 0) -
        (if InSubtree g n w i then 1 else 0)) =
      (by classical exact (if s = Sum.inr w then (1 : ℤ) else 0) -
        (if s = Sum.inl w then 1 else 0)) := by
  classical cases s with
  | inl y =>
    rcases hs with ⟨hy0, _, hi0, hj0⟩ | ⟨hy1, rfl, hj, _⟩
    · simp [not_inSubtree_of_val_zero g n hw hi0, not_inSubtree_of_val_zero g n hw hj0,
        show y ≠ w from fun h ↦ by omega]
    · rw [show j = divFin i g from Fin.ext hj]; by_cases hiw : i = w
      · subst hiw; have hnot : ¬ InSubtree g n i (divFin i g) :=
          fun h ↦ ((inSubtree_div_iff g n hg hw hy1).mp h).2 rfl
        simp [hnot, inSubtree_self]
      · rw [inSubtree_div_iff g n hg hw hy1]; simp [hiw]
  | inr y =>
    rcases hs with ⟨hy0, _, hi0, hj0⟩ | ⟨hy1, rfl, hi, _⟩
    · simp [not_inSubtree_of_val_zero g n hw hi0, not_inSubtree_of_val_zero g n hw hj0,
        show y ≠ w from fun h ↦ by omega]
    · rw [show i = divFin j g from Fin.ext hi]; by_cases hjw : j = w
      · subst hjw; have hnot : ¬ InSubtree g n j (divFin j g) :=
          fun h ↦ ((inSubtree_div_iff g n hg hw hy1).mp h).2 rfl
        simp [hnot, inSubtree_self]
      · rw [inSubtree_div_iff g n hg hw hy1]; simp [hjw]

private lemma walk_subtree_flow (g n k : ℕ) (hg : 2 ≤ g) (hk : 0 < g)
    {p q : Fin n × Fin n} (W : Walk g n k hk p q) {w : Fin n} (hw : 1 ≤ w.1) :
    (by classical exact (if InSubtree g n w p.2 then (1 : ℤ) else 0) -
        (if InSubtree g n w p.1 then 1 else 0)) =
      (walkDeg W.1.2 (Sum.inr w) : ℤ) - (walkDeg W.1.2 (Sum.inl w) : ℤ) := by
  classical
  have hsum : ∀ m (hm : m ≤ k + k),
      (if InSubtree g n w (W.1.1 ⟨m, by omega⟩) then (1 : ℤ) else 0) -
        (if InSubtree g n w (W.1.1 0) then 1 else 0) =
      ∑ t : Fin m, ((if W.1.2 ⟨t.1, by omega⟩ = Sum.inr w then (1 : ℤ) else 0) -
        (if W.1.2 ⟨t.1, by omega⟩ = Sum.inl w then 1 else 0)) := by
    intro m hm; induction m with
    | zero => rw [show (⟨0, by omega⟩ : Fin (k + k + 1)) = 0 from rfl]; simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [← ih (by omega)]
      have hstep := subtree_step_flow g n hg hw (walk_step_spec W m (by omega)); linarith
  have hfull := hsum (k + k) le_rfl
  rw [W.2.1, show (⟨k + k, by omega⟩ : Fin (k + k + 1)) = Fin.last (k + k) from rfl,
    W.2.2.1] at hfull
  rw [hfull]; simp [walkDeg_apply, Finset.sum_sub_distrib]

private def vertexHeight (g n k : ℕ) (x : Fin n) : ℕ :=
  Finset.card ((Finset.range k).filter fun m ↦ 1 ≤ x.1 / g ^ m)
private lemma vertexHeight_le (g n k : ℕ) (x : Fin n) : vertexHeight g n k x ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma vertexHeight_div (g n k : ℕ) (_hg : 2 ≤ g) (hkn : n ≤ g ^ k) {y : Fin n}
    (hy : 1 ≤ y.1) : vertexHeight g n k y = vertexHeight g n k (divFin y g) + 1 := by
  have hk1 : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega] at hkn; simp at hkn; omega
  have hset : ((Finset.range k).filter fun m ↦ 1 ≤ y.1 / g ^ m) =
      insert 0 (((Finset.range (k - 1)).filter fun m ↦ 1 ≤ (y.1 / g) / g ^ m).image (· + 1)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    cases m with
    | zero => simp [hy]; omega
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.succ_inj,
        Nat.div_div_eq_div_mul, ← pow_succ']
      exact ⟨fun h ↦ ⟨m, ⟨by omega, h.2⟩, rfl⟩, by rintro ⟨m', hm', rfl⟩; exact ⟨by omega, hm'.2⟩⟩
  have htop : (y.1 / g) / g ^ (k - 1) = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show k - 1 + 1 = k by omega]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le y.2 hkn)
  have hrange : ((Finset.range k).filter fun m ↦ 1 ≤ (y.1 / g) / g ^ m) =
      ((Finset.range (k - 1)).filter fun m ↦ 1 ≤ (y.1 / g) / g ^ m) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨by omega, h.2⟩⟩
    by_contra hge; rw [show m = k - 1 by omega, htop] at h; omega
  simp only [vertexHeight, hset]
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  dsimp [divFin]; exact congr_arg (· + 1) (congr_arg Finset.card hrange.symm)

private lemma inSubtree_height_lt (g n k : ℕ) (hg : 2 ≤ g) (hkn : n ≤ g ^ k) {w y : Fin n}
    (hw : 1 ≤ w.1) (hsub : InSubtree g n w y) (hyw : y ≠ w) :
    vertexHeight g n k w < vertexHeight g n k y := by
  rcases hsub with ⟨m, hm⟩; induction m generalizing y with
  | zero => simp only [pow_zero, Nat.div_one] at hm; exact absurd (Fin.ext hm) hyw
  | succ m ih =>
    have hy1 : 1 ≤ y.1 := by by_contra h0; rw [show y.1 = 0 by omega, Nat.zero_div] at hm; omega
    have hp_eq : (divFin y g).1 / g ^ m = w.1 := by
      dsimp [divFin]; rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [vertexHeight_div g n k hg hkn hy1]
    by_cases hpw : divFin y g = w
    · rw [hpw]; omega
    · exact Nat.lt_succ_of_lt (ih hpw hp_eq)

private lemma inSubtree_ancestors_card_le (g n k : ℕ) (hg : 2 ≤ g) (hkn : n ≤ g ^ k)
    {w x : Fin n} (_hw : 1 ≤ w.1) (_hsub : InSubtree g n w x) :
    (by classical exact Finset.card (Finset.univ.filter fun y : Fin n ↦
      vertexHeight g n k w < vertexHeight g n k y ∧ InSubtree g n y x)) ≤
      k - vertexHeight g n k w := by
  classical
  have hinj : Set.InjOn (vertexHeight g n k)
      (Finset.univ.filter fun y : Fin n ↦
        vertexHeight g n k w < vertexHeight g n k y ∧ InSubtree g n y x) := by
    intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy₁ hy₂
    rcases hy₁.2 with ⟨m₁, hm₁⟩; rcases hy₂.2 with ⟨m₂, hm₂⟩
    have hy1_1 : 1 ≤ y₁.1 := by
      by_contra h0
      have : vertexHeight g n k y₁ = 0 := by simp [vertexHeight, show y₁.1 = 0 by omega]
      omega
    have hy2_1 : 1 ≤ y₂.1 := by
      by_contra h0
      have : vertexHeight g n k y₂ = 0 := by simp [vertexHeight, show y₂.1 = 0 by omega]
      omega
    have hm12 : m₁ = m₂ := by
      by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hdiv : y₁.1 / g ^ (m₂ - m₁) = y₂.1 := by
          rw [← hm₁, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt), hm₂]
        have hne12 : y₁ ≠ y₂ := fun h ↦ by
          subst h
          exact Nat.ne_of_lt (Nat.div_lt_self hy2_1 (Nat.one_lt_pow (by omega) (by omega))) hdiv
        exact Nat.ne_of_gt (inSubtree_height_lt g n k hg hkn hy2_1 ⟨m₂ - m₁, hdiv⟩ hne12) heq
      · have hdiv : y₂.1 / g ^ (m₁ - m₂) = y₁.1 := by
          rw [← hm₂, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt), hm₁]
        have hne21 : y₂ ≠ y₁ := fun h ↦ by
          subst h
          exact Nat.ne_of_lt (Nat.div_lt_self hy1_1 (Nat.one_lt_pow (by omega) (by omega))) hdiv
        exact Nat.ne_of_lt (inSubtree_height_lt g n k hg hkn hy1_1 ⟨m₁ - m₂, hdiv⟩ hne21) heq
    ext; rw [← hm₁, ← hm₂, hm12]
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := Finset.Ioc (vertexHeight g n k w) k) fun h hh ↦ ?_).trans
    (by simp)
  rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  exact Finset.mem_Ioc.mpr ⟨hy.1, vertexHeight_le g n k y⟩

private lemma canon_walkDeg_inl (g n k : ℕ) (hg : 2 ≤ g) (hkn : n ≤ g ^ k)
    (p : Fin n × Fin n) {w : Fin n} (hw : 1 ≤ w.1) :
    walkDeg (canonGamma g n k p) (Sum.inl w) =
      by classical exact if InSubtree g n w p.1 then 1 else 0 := by
  classical simp only [walkDeg_apply]
  have h2 : (∑ t : Fin k,
      if canonGamma g n k p (Fin.natAdd k t) = Sum.inl w then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by simp [canonGamma]
  have hsplit : (∑ t : Fin (k + k), if canonGamma g n k p t = Sum.inl w then (1 : ℕ) else 0) =
      ∑ t : Fin k, if p.1.1 / g ^ t.1 = w.1 then 1 else 0 := by
    rw [Fin.sum_univ_add, h2, add_zero]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcg : canonGamma g n k p (Fin.castAdd k t) = Sum.inl (divFin p.1 (g ^ t.1)) := by
      dsimp [canonGamma]; exact ite_eq_left_iff.mpr (fun h ↦ absurd t.2 h)
    rw [hcg]; simp only [Sum.inl.injEq, Fin.ext_iff, divFin]
  rw [hsplit]; by_cases hsub : InSubtree g n w p.1
  · rw [ite_eq_left (by simp [hsub])]; rcases hsub with ⟨m, hm⟩
    have hmk : m < k := by
      by_contra hge
      have hdiv0 : p.1.1 / g ^ m = 0 := Nat.div_eq_of_lt
        (lt_of_lt_of_le (lt_of_lt_of_le p.1.2 hkn) (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    rw [Finset.sum_eq_single ⟨m, hmk⟩]
    · simp [hm]
    · intro t _ htm; have hne : p.1.1 / g ^ t.1 ≠ w.1 := by
        intro heq; have hmt : m ≠ t.1 := fun h ↦ htm (Fin.ext h.symm)
        rcases Nat.lt_or_gt_of_ne hmt with hlt | hgt
        · rw [show t.1 = m + (t.1 - m) by omega, pow_add, ← Nat.div_div_eq_div_mul] at heq
          exact Nat.ne_of_lt (Nat.div_lt_self (by omega : 0 < p.1.1 / g ^ m)
            (Nat.one_lt_pow (by omega) (by omega))) (heq.trans hm.symm)
        · rw [show m = t.1 + (m - t.1) by omega, pow_add, ← Nat.div_div_eq_div_mul] at hm
          exact Nat.ne_of_lt (Nat.div_lt_self (by omega : 0 < p.1.1 / g ^ t.1)
            (Nat.one_lt_pow (by omega) (by omega))) (hm.trans heq.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (by simp [hsub]), Finset.sum_eq_zero]
    intro t _; exact ite_eq_right fun h ↦ hsub ⟨t.1, h⟩

private lemma exists_leave_subtree_before (g n k : ℕ) (hg : 2 ≤ g) (hk : 0 < g)
    {p q : Fin n × Fin n} (W : Walk g n k hk p q) {w : Fin n} (hw : 1 ≤ w.1)
    (hstart : InSubtree g n w p.1) {m : ℕ} (hm : m ≤ k + k)
    (hend : ¬ InSubtree g n w (W.1.1 ⟨m, by omega⟩)) :
    ∃ t : Fin (k + k), t.1 < m ∧ W.1.2 t = Sum.inl w := by
  by_contra hall; push Not at hall
  have hind : ∀ r (hr : r ≤ m), InSubtree g n w (W.1.1 ⟨r, by omega⟩) := by
    intro r hr; induction r with
    | zero => rw [show (⟨0, by omega⟩ : Fin (k + k + 1)) = 0 from rfl, W.2.1]; exact hstart
    | succ r ihr =>
      have hprev := ihr (by omega); have hstr := walk_step_spec W r (by omega)
      cases hγr : W.1.2 ⟨r, by omega⟩ with
      | inl u =>
        rw [hγr] at hstr; rcases hstr with ⟨_, _, hi0, _⟩ | ⟨hu1, hiu, hju, _⟩
        · exact absurd hprev (not_inSubtree_of_val_zero g n hw hi0)
        · have huw : u ≠ w := fun h ↦ hall ⟨r, by omega⟩ (by dsimp; omega) (h ▸ hγr)
          rw [show W.1.1 ⟨r + 1, by omega⟩ = divFin u g from Fin.ext hju]
          exact (inSubtree_div_iff g n hg hw hu1).mpr ⟨hiu ▸ hprev, huw⟩
      | inr u =>
        rw [hγr] at hstr; rcases hstr with ⟨_, _, hi0, _⟩ | ⟨hu1, hju, hiu, _⟩
        · exact absurd hprev (not_inSubtree_of_val_zero g n hw hi0)
        · rw [show W.1.1 ⟨r, by omega⟩ = divFin u g from Fin.ext hiu] at hprev
          rw [hju]; exact ((inSubtree_div_iff g n hg hw hu1).mp hprev).1
  exact hend (hind m le_rfl)

private lemma walkDeg_count_of_target_deg (g n k : ℕ) (hg : 2 ≤ g) (hk1 : 1 ≤ k) (hkn : n ≤ g ^ k)
    (σ : Equiv.Perm (Fin n × Fin n))
    (W : (q : Fin n × Fin n) → Walk g n k (by omega) (σ q) q)
    (hdeg : (∑ q : Fin n × Fin n, walkDeg (W q).1.2) =
      ∑ q : Fin n × Fin n, walkDeg (canonGamma g n k q)) :
    ∀ (w : Fin n), 1 ≤ w.1 →
      (∀ q : Fin n × Fin n,
        walkDeg (W q).1.2 (Sum.inl w) =
          by classical exact if InSubtree g n w (σ q).1 then 1 else 0) ∧
      (∀ q : Fin n × Fin n,
        walkDeg (W q).1.2 (Sum.inr w) =
          by classical exact if InSubtree g n w (σ q).2 then 1 else 0) := by
  classical
  suffices hstrong : ∀ h : ℕ, ∀ w : Fin n, 1 ≤ w.1 → k - vertexHeight g n k w = h →
      (∀ q : Fin n × Fin n,
        walkDeg (W q).1.2 (Sum.inl w) = if InSubtree g n w (σ q).1 then 1 else 0) ∧
      (∀ q : Fin n × Fin n,
        walkDeg (W q).1.2 (Sum.inr w) = if InSubtree g n w (σ q).2 then 1 else 0) from
    fun w hw ↦ hstrong (k - vertexHeight g n k w) w hw rfl
  intro h; induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro w hw hwh
    have hwh_le := vertexHeight_le g n k w
    have hge1 : ∀ q : Fin n × Fin n, InSubtree g n w (σ q).1 →
        1 ≤ walkDeg (W q).1.2 (Sum.inl w) := by
      intro q hsub1; have hflow := walk_subtree_flow g n k hg (by omega) (W q) hw
      by_cases hsub2 : InSubtree g n w (σ q).2
      · by_cases htop : vertexHeight g n k w = k
        · have hq1w : (σ q).1 = w := by
            by_contra hne; have := inSubtree_height_lt g n k hg hkn hw hsub1 hne
            have := vertexHeight_le g n k (σ q).1; omega
          have hst0 := walk_step_spec (W q) 0 (by omega)
          have hz0 : (W q).1.1 ⟨0, by omega⟩ = w := (W q).2.1.trans hq1w
          cases hγ0 : (W q).1.2 ⟨0, by omega⟩ with
          | inl y =>
            rw [hγ0] at hst0; rcases hst0 with ⟨_, _, hi0, _⟩ | ⟨_, hiy, _, _⟩
            · rw [hz0] at hi0; omega
            · exact walkDeg_pos_of_eq _ _ ((hiy.symm.trans hz0) ▸ hγ0)
          | inr y =>
            rw [hγ0] at hst0; rcases hst0 with ⟨_, _, hi0, _⟩ | ⟨hy1, _, hi, _⟩
            · rw [hz0] at hi0; omega
            · rw [hz0] at hi; have hy_sub : InSubtree g n w y := ⟨1, by simpa using hi.symm⟩
              have hyw : y ≠ w := fun heq ↦ by
                subst heq; have := Nat.div_lt_self hy1 (by omega : 1 < g); omega
              have := inSubtree_height_lt g n k hg hkn hw hy_sub hyw
              have := vertexHeight_le g n k y; omega
        · by_cases hex_out : ∃ t : Fin (k + k + 1), ¬ InSubtree g n w ((W q).1.1 t)
          · rcases hex_out with ⟨t₀, ht₀⟩
            rcases exists_leave_subtree_before g n k hg (by omega) (W q) hw hsub1 (by omega)
              ht₀ with ⟨t, _, ht⟩
            exact walkDeg_pos_of_eq _ _ ht
          · push Not at hex_out; exfalso
            let S_L : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦
              vertexHeight g n k w < vertexHeight g n k y ∧ InSubtree g n y (σ q).1
            let S_R : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦
              vertexHeight g n k w < vertexHeight g n k y ∧ InSubtree g n y (σ q).2
            have hmap : Set.MapsTo (W q).1.2 (Finset.univ : Finset (Fin (k + k)))
                (↑(S_L.image Sum.inl ∪ S_R.image Sum.inr) : Set (Fin n ⊕ Fin n)) := by
              intro t _; have hst := (W q).2.2.2 t
              have hz_in := hex_out t.castSucc; have hz_out := hex_out t.succ
              cases hγt : (W q).1.2 t with
              | inl y =>
                rw [hγt] at hst; rcases hst with ⟨_, _, hi0, _⟩ | ⟨hy1, hiy, hj, _⟩
                · exact absurd hz_in (not_inSubtree_of_val_zero g n hw hi0)
                · have hy_sub : InSubtree g n w y := by rwa [← hiy]
                  have hyw : y ≠ w := by
                    rintro rfl
                    rw [show (W q).1.1 t.succ = divFin y g from Fin.ext hj] at hz_out
                    exact ((inSubtree_div_iff g n hg hw hy1).mp hz_out).2 rfl
                  have hhy := inSubtree_height_lt g n k hg hkn hw hy_sub hyw
                  have := vertexHeight_le g n k y
                  have hih := (ih (k - vertexHeight g n k y) (by omega) y hy1 rfl).1 q
                  have hpos := walkDeg_pos_of_eq (W q).1.2 (Sum.inl y) hγt
                  have hsub_y : InSubtree g n y (σ q).1 := by split_ifs at hih with hs <;> omega
                  exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhy, hsub_y⟩, rfl⟩))
              | inr y =>
                rw [hγt] at hst; rcases hst with ⟨_, _, _, hj0⟩ | ⟨hy1, hjy, hi, _⟩
                · exact absurd hz_out (not_inSubtree_of_val_zero g n hw hj0)
                · have hy_sub : InSubtree g n w y := by rwa [← hjy]
                  have hyw : y ≠ w := by
                    rintro rfl
                    rw [show (W q).1.1 t.castSucc = divFin y g from Fin.ext hi] at hz_in
                    exact ((inSubtree_div_iff g n hg hw hy1).mp hz_in).2 rfl
                  have hhy := inSubtree_height_lt g n k hg hkn hw hy_sub hyw
                  have := vertexHeight_le g n k y
                  have hih := (ih (k - vertexHeight g n k y) (by omega) y hy1 rfl).2 q
                  have hpos := walkDeg_pos_of_eq (W q).1.2 (Sum.inr y) hγt
                  have hsub_y : InSubtree g n y (σ q).2 := by split_ifs at hih with hs <;> omega
                  exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhy, hsub_y⟩, rfl⟩))
            have hinj_t : Set.InjOn (W q).1.2 (Finset.univ : Finset (Fin (k + k))) := by
              intro t₁ _ t₂ _ heq
              rcases Finset.mem_union.mp
                (Finset.mem_coe.mp (hmap (Finset.mem_univ t₁))) with hl | hr
              · rcases Finset.mem_image.mp hl with ⟨y, hy, hy_eq⟩
                dsimp [S_L] at hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                have hy1 : 1 ≤ y.1 := by
                  by_contra h0
                  have : vertexHeight g n k y = 0 := by simp [vertexHeight, show y.1 = 0 by omega]
                  omega
                have hhy := hy.1; have := vertexHeight_le g n k y
                have hdeg1 := (ih (k - vertexHeight g n k y) (by omega) y hy1 rfl).1 q
                have hle1 : walkDeg (W q).1.2 (Sum.inl y) ≤ 1 := by split_ifs at hdeg1 <;> omega
                by_contra hne
                have := walkDeg_ge_two_of_ne (W q).1.2 (Sum.inl y) hne hy_eq.symm
                  (hy_eq.trans heq).symm
                omega
              · rcases Finset.mem_image.mp hr with ⟨y, hy, hy_eq⟩
                dsimp [S_R] at hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                have hy1 : 1 ≤ y.1 := by
                  by_contra h0
                  have : vertexHeight g n k y = 0 := by simp [vertexHeight, show y.1 = 0 by omega]
                  omega
                have hhy := hy.1; have := vertexHeight_le g n k y
                have hdeg1 := (ih (k - vertexHeight g n k y) (by omega) y hy1 rfl).2 q
                have hle1 : walkDeg (W q).1.2 (Sum.inr y) ≤ 1 := by split_ifs at hdeg1 <;> omega
                by_contra hne
                have := walkDeg_ge_two_of_ne (W q).1.2 (Sum.inr y) hne hy_eq.symm
                  (hy_eq.trans heq).symm
                omega
            have hcard : k + k ≤ (S_L.image Sum.inl ∪ S_R.image Sum.inr).card := by
              simpa only [Finset.card_univ, Fintype.card_fin] using
                Finset.card_le_card_of_injOn (W q).1.2 hmap hinj_t
            have hcard_u : (S_L.image Sum.inl ∪ S_R.image Sum.inr).card ≤ S_L.card + S_R.card :=
              (Finset.card_union_le _ _).trans
                (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            have hSL : S_L.card ≤ k - vertexHeight g n k w :=
              inSubtree_ancestors_card_le g n k hg hkn hw hsub1
            have hSR : S_R.card ≤ k - vertexHeight g n k w :=
              inSubtree_ancestors_card_le g n k hg hkn hw hsub2
            have hfh : 1 ≤ vertexHeight g n k w := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by simpa using hw⟩⟩
            omega
      · simp only [hsub1, ↓reduceIte] at hflow
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsub2)] at hflow; omega
    have hsumL : (∑ q : Fin n × Fin n, walkDeg (W q).1.2 (Sum.inl w)) =
        ∑ q : Fin n × Fin n, if InSubtree g n w (σ q).1 then 1 else 0 := by
      have h0 : ∑ q : Fin n × Fin n, walkDeg (W q).1.2 (Sum.inl w) =
          ∑ q : Fin n × Fin n, walkDeg (canonGamma g n k q) (Sum.inl w) := by
        simpa only [Finsupp.applyAddHom_apply, map_sum] using
          congr_arg (Finsupp.applyAddHom (Sum.inl w)) hdeg
      simp only [canon_walkDeg_inl g n k hg hkn _ hw] at h0
      rw [h0]
      exact (Equiv.sum_comp σ (fun p : Fin n × Fin n ↦ if InSubtree g n w p.1 then 1 else 0)).symm
    have hL : ∀ q : Fin n × Fin n,
        walkDeg (W q).1.2 (Sum.inl w) = if InSubtree g n w (σ q).1 then 1 else 0 := by
      have hdiff : ∑ q : Fin n × Fin n,
          ((walkDeg (W q).1.2 (Sum.inl w) : ℤ) - if InSubtree g n w (σ q).1 then 1 else 0) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]; exact_mod_cast hsumL
      have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)),
          (0 : ℤ) ≤ (walkDeg (W q).1.2 (Sum.inl w) : ℤ) -
            if InSubtree g n w (σ q).1 then 1 else 0 := by
        intro q _; by_cases hs : InSubtree g n w (σ q).1
        · have := hge1 q hs; rw [ite_eq_left (by simp [hs])]; omega
        · rw [ite_eq_right (by simp [hs])]; omega
      intro q; have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff q (Finset.mem_univ q)
      by_cases hs : InSubtree g n w (σ q).1
      · rw [ite_eq_left (by simp [hs])] at h0 ⊢; omega
      · rw [ite_eq_right (by simp [hs])] at h0 ⊢; omega
    refine ⟨hL, fun q ↦ ?_⟩
    have hflow := walk_subtree_flow g n k hg (by omega) (W q) hw
    rw [hL q] at hflow
    by_cases h1 : InSubtree g n w (σ q).1 <;> by_cases h2 : InSubtree g n w (σ q).2 <;>
      simp only [h1, h2, ↓reduceIte] at hflow ⊢ <;> omega

private lemma stay_in_subtree_height_bound (g n k : ℕ) (hg : 2 ≤ g) (hkn : n ≤ g ^ k)
    {p q : Fin n × Fin n} (W : Walk g n k (by omega) p q) {y : Fin n} (hy1 : 1 ≤ y.1)
    {t : Fin (k + k)} (htk : t.1 < k) (hy_init : W.1.1 t.succ = y)
    (hno_leave : ∀ w : Fin n, 1 ≤ w.1 → InSubtree g n y w →
      ∀ t₂ : Fin (k + k), t.1 + 1 ≤ t₂.1 → W.1.2 t₂ ≠ Sum.inl w) :
    k + k - t.1 ≤ vertexHeight g n k p.2 := by
  have hstay : ∀ d (hd : t.1 + 1 + d ≤ k + k),
      InSubtree g n y (W.1.1 ⟨t.1 + 1 + d, by omega⟩) ∧
      (1 ≤ d → d + 1 ≤ vertexHeight g n k (W.1.1 ⟨t.1 + 1 + d, by omega⟩)) := by
    intro d hd; induction d with
    | zero =>
      rw [show (⟨t.1 + 1 + 0, by omega⟩ : Fin (k + k + 1)) = t.succ from rfl, hy_init]
      exact ⟨inSubtree_self g n y, fun h ↦ by omega⟩
    | succ d ihd =>
      rcases ihd (by omega) with ⟨hsubd, hht⟩
      have hstd := walk_step_spec W (t.1 + 1 + d) (by omega)
      cases hγd : W.1.2 ⟨t.1 + 1 + d, by omega⟩ with
      | inl w =>
        rw [hγd] at hstd; rcases hstd with ⟨_, _, hi0, _⟩ | ⟨hw1, hiw, _, _⟩
        · exact absurd hsubd (not_inSubtree_of_val_zero g n hy1 hi0)
        · exact absurd hγd (hno_leave w hw1 (hiw ▸ hsubd) ⟨t.1 + 1 + d, by omega⟩ (by dsimp; omega))
      | inr w =>
        rw [hγd] at hstd; rcases hstd with ⟨_, _, hi0, _⟩ | ⟨hw1, hjw, hiw, _⟩
        · exact absurd hsubd (not_inSubtree_of_val_zero g n hy1 hi0)
        · have hi_eq : W.1.1 ⟨t.1 + 1 + d, by omega⟩ = divFin w g := Fin.ext hiw
          rw [hi_eq] at hsubd
          rw [show (⟨t.1 + 1 + (d + 1), by omega⟩ : Fin (k + k + 1)) = ⟨t.1 + 1 + d + 1, by omega⟩
            by ext; dsimp; omega, hjw]
          refine ⟨((inSubtree_div_iff g n hg hy1 hw1).mp hsubd).1, fun _ ↦ ?_⟩
          rw [vertexHeight_div g n k hg hkn hw1, ← hi_eq]
          cases d with
          | zero =>
            rw [show (⟨t.1 + 1 + 0, by omega⟩ : Fin (k + k + 1)) = t.succ from rfl, hy_init]
            have hy_ht : 1 ≤ vertexHeight g n k y := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by simpa using hy1⟩⟩
            omega
          | succ d => have := hht (by omega); omega
  rcases hstay (k + k - (t.1 + 1)) (by omega) with ⟨_, hht⟩
  rw [show (⟨t.1 + 1 + (k + k - (t.1 + 1)), by omega⟩ : Fin (k + k + 1)) =
    Fin.last (k + k) by ext; simp, W.2.2.1] at hht
  have := hht (by omega); omega

private lemma perm_eq_one_of_target_deg (g n k : ℕ) (hg : 2 ≤ g) (hk1 : 1 ≤ k) (hkn : n ≤ g ^ k)
    (σ : Equiv.Perm (Fin n × Fin n))
    (W : (q : Fin n × Fin n) → Walk g n k (by omega) (σ q) q)
    (hdeg : (∑ q : Fin n × Fin n, walkDeg (W q).1.2) =
      ∑ q : Fin n × Fin n, walkDeg (canonGamma g n k q)) : σ = 1 := by
  classical
  let hk0 : 0 < g := by omega
  have hcount := walkDeg_count_of_target_deg g n k hg hk1 hkn σ W hdeg
  refine Equiv.ext fun q ↦ ?_
  set v' := (σ q).1; set u' := (σ q).2
  have hL_all : ∀ w : Fin n, 1 ≤ w.1 →
      walkDeg (W q).1.2 (Sum.inl w) = if InSubtree g n w v' then 1 else 0 := fun w hw ↦
    (hcount w hw).1 q
  have hno_inr_lt_k : ∀ y : Fin n, 1 ≤ y.1 → ∀ t : Fin (k + k), t.1 < k →
      (W q).1.2 t ≠ Sum.inr y := by
    intro y hy1 t htk hγt; have hst := (W q).2.2.2 t; rw [hγt] at hst
    rcases hst with ⟨hy0, _, _, _⟩ | ⟨_, hjy, hi, _⟩
    · omega
    · have hi_eq : (W q).1.1 t.castSucc = divFin y g := Fin.ext hi
      have hno_leave : ∀ w : Fin n, 1 ≤ w.1 → InSubtree g n y w →
          ∀ t₂ : Fin (k + k), t.1 + 1 ≤ t₂.1 → (W q).1.2 t₂ ≠ Sum.inl w := by
        intro w hw1 hsubw t₂ ht₂ hγ2; have hLw := hL_all w hw1
        by_cases hsub_v : InSubtree g n w v'
        · have hnot_tw : ¬ InSubtree g n w ((W q).1.1 t.castSucc) := by
            rw [hi_eq]; intro h; have h1 := ((inSubtree_div_iff g n hg hw1 hy1).mp h).1
            by_cases hyw : y = w
            · subst hyw; exact ((inSubtree_div_iff g n hg hw1 hy1).mp h).2 rfl
            · have := inSubtree_height_lt g n k hg hkn hy1 hsubw (Ne.symm hyw)
              have := inSubtree_height_lt g n k hg hkn hw1 h1 hyw; omega
          rcases exists_leave_subtree_before g n k hg hk0 (W q) hw1 hsub_v (by omega)
            hnot_tw with ⟨t₁, ht₁t, ht₁⟩
          have hne : t₁ ≠ t₂ := fun h ↦ by have := congr_arg Fin.val h; omega
          have := walkDeg_ge_two_of_ne (W q).1.2 (Sum.inl w) hne ht₁ hγ2
          split_ifs at hLw; omega
        · have := walkDeg_pos_of_eq (W q).1.2 (Sum.inl w) hγ2; split_ifs at hLw; omega
      have hle := stay_in_subtree_height_bound g n k hg hkn (W q) hy1 htk hjy hno_leave
      have := vertexHeight_le g n k (σ q).2; omega
  have hprefix : ∀ (r : ℕ) (hr : r ≤ k),
      ((W q).1.1 ⟨r, by omega⟩).1 = v'.1 / g ^ r ∧
      (∀ t : Fin (k + k), t.1 < r → (heapWords g n k hk0 q t).1 = (v'.1 / g ^ t.1) % g) ∧
      (∀ (m : ℕ) (hm : m < r), 1 ≤ v'.1 / g ^ m →
        (W q).1.2 ⟨m, by omega⟩ = Sum.inl (divFin v' (g ^ m))) := by
    intro r hr; induction r with
    | zero =>
      refine ⟨?_, fun t ht ↦ by omega, fun m hm _ ↦ by omega⟩
      rw [show (⟨0, by omega⟩ : Fin (k + k + 1)) = 0 from rfl, (W q).2.1]; simp [v']
    | succ r ih =>
      rcases ih (by omega) with ⟨hzr, hwords_lt, hγ_lt⟩
      have hst := walk_step_spec (W q) r (by omega)
      set x := v'.1 / g ^ r
      have hx_div : v'.1 / g ^ (r + 1) = x / g := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have hstep_res : ((W q).1.1 ⟨r + 1, by omega⟩).1 = x / g ∧
          (heapWords g n k hk0 q ⟨r, by omega⟩).1 = x % g ∧
          (1 ≤ x → (W q).1.2 ⟨r, by omega⟩ = Sum.inl (divFin v' (g ^ r))) := by
        cases hγr : (W q).1.2 ⟨r, by omega⟩ with
        | inl y =>
          rw [hγr] at hst; rcases hst with ⟨_, hc0, hi0, hj0⟩ | ⟨_, hiy, hj, hc⟩
          · have hx0 : x = 0 := hzr.symm.trans hi0
            exact ⟨hj0.trans (by simp [hx0]), hc0.trans (by simp [hx0]), fun h ↦ by omega⟩
          · have hyx : y.1 = x := (congr_arg Fin.val hiy).symm.trans hzr
            refine ⟨hj.trans (by rw [hyx]), hc.trans (by rw [hyx]), fun _ ↦ ?_⟩
            congr 1; ext; exact hyx
        | inr y =>
          rw [hγr] at hst; rcases hst with ⟨_, hc0, hi0, hj0⟩ | ⟨hy1, _, _, _⟩
          · have hx0 : x = 0 := hzr.symm.trans hi0
            exact ⟨hj0.trans (by simp [hx0]), hc0.trans (by simp [hx0]), fun h ↦ by omega⟩
          · exact absurd hγr (hno_inr_lt_k y hy1 ⟨r, by omega⟩ (by dsimp; omega))
      refine ⟨hstep_res.1.trans hx_div.symm, fun t ht ↦ ?_, fun m hm hpos ↦ ?_⟩
      · by_cases htr : t.1 < r
        · exact hwords_lt t htr
        · rw [show t = ⟨r, by omega⟩ by ext; dsimp; omega]; exact hstep_res.2.1
      · by_cases hmr : m < r
        · exact hγ_lt m hmr hpos
        · have hmeq : m = r := by omega
          subst hmeq; exact hstep_res.2.2 hpos
  rcases hprefix k le_rfl with ⟨_, hwords_first, hγ_first⟩
  have hno_inl_ge_k : ∀ w : Fin n, 1 ≤ w.1 → ∀ t : Fin (k + k), k ≤ t.1 →
      (W q).1.2 t ≠ Sum.inl w := by
    intro w hw t ht hγt; have hLw := hL_all w hw
    by_cases hsub : InSubtree g n w v'
    · rcases hsub with ⟨m, hm⟩
      have hmk : m < k := by
        by_contra hge
        have hdiv0 : v'.1 / g ^ m = 0 := Nat.div_eq_of_lt
          (lt_of_lt_of_le (lt_of_lt_of_le v'.2 hkn) (Nat.pow_le_pow_right (by omega) (by omega)))
        omega
      have hγm := hγ_first m hmk (by omega)
      rw [show divFin v' (g ^ m) = w from Fin.ext hm] at hγm
      have hne : (⟨m, by omega⟩ : Fin (k + k)) ≠ t := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      have := walkDeg_ge_two_of_ne (W q).1.2 (Sum.inl w) hne hγm hγt
      have hsub' : InSubtree g n w v' := ⟨m, hm⟩; split_ifs at hLw; omega
    · have := walkDeg_pos_of_eq (W q).1.2 (Sum.inl w) hγt; split_ifs at hLw; omega
  have hsuffix : ∀ (r : ℕ) (hr : r ≤ k),
      ((W q).1.1 ⟨k + k - r, by omega⟩).1 = u'.1 / g ^ r ∧
      ∀ t : Fin (k + k), k + k - r ≤ t.1 →
        (heapWords g n k hk0 q t).1 = (u'.1 / g ^ (k + k - 1 - t.1)) % g := by
    intro r hr; induction r with
    | zero =>
      refine ⟨?_, fun t ht ↦ by omega⟩
      rw [show (⟨k + k - 0, by omega⟩ : Fin (k + k + 1)) = Fin.last (k + k) by ext; simp,
        (W q).2.2.1]; simp [u']
    | succ r ih =>
      rcases ih (by omega) with ⟨hzr, hwords_gt⟩
      have hst := walk_step_spec (W q) (k + k - (r + 1)) (by omega)
      rw [show (⟨k + k - (r + 1) + 1, by omega⟩ : Fin (k + k + 1)) = ⟨k + k - r, by omega⟩
        by ext; dsimp; omega] at hst
      set x := u'.1 / g ^ r
      have hx_div : u'.1 / g ^ (r + 1) = x / g := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have hstep_res : ((W q).1.1 ⟨k + k - (r + 1), by omega⟩).1 = x / g ∧
          (heapWords g n k hk0 q ⟨k + k - (r + 1), by omega⟩).1 = x % g := by
        cases hγr : (W q).1.2 ⟨k + k - (r + 1), by omega⟩ with
        | inl y =>
          rw [hγr] at hst; rcases hst with ⟨_, hc0, hi0, hj0⟩ | ⟨hy1, _, _, _⟩
          · have hx0 : x = 0 := hzr.symm.trans hj0
            exact ⟨hi0.trans (by simp [hx0]), hc0.trans (by simp [hx0])⟩
          · exact absurd hγr (hno_inl_ge_k y hy1 ⟨k + k - (r + 1), by omega⟩ (by dsimp; omega))
        | inr y =>
          rw [hγr] at hst; rcases hst with ⟨_, hc0, hi0, hj0⟩ | ⟨_, hjy, hi, hc⟩
          · have hx0 : x = 0 := hzr.symm.trans hj0
            exact ⟨hi0.trans (by simp [hx0]), hc0.trans (by simp [hx0])⟩
          · have hyx : y.1 = x := (congr_arg Fin.val hjy).symm.trans hzr
            exact ⟨hi.trans (by rw [hyx]), hc.trans (by rw [hyx])⟩
      refine ⟨hstep_res.1.trans hx_div.symm, fun t ht ↦ ?_⟩
      by_cases htr : k + k - r ≤ t.1
      · exact hwords_gt t htr
      · rw [show t = ⟨k + k - (r + 1), by omega⟩ by ext; dsimp; omega, hstep_res.2,
          show k + k - 1 - (k + k - (r + 1)) = r by omega]
  rcases hsuffix k le_rfl with ⟨_, hwords_second⟩
  dsimp [v', u'] at hwords_first hwords_second
  have hwords_eq : heapWords g n k hk0 q = heapWords g n k hk0 (σ q) := by
    ext t; conv_rhs => rw [heapWords_val]
    split_ifs with htk
    · exact hwords_first t htk
    · exact hwords_second t (by omega)
  exact (heapWords_injective g n k hk0 hkn hwords_eq).symm

/-- For every `2 ≤ g` and `1 ≤ n`, there exist `n ^ 2` words of length `2 * Nat.clog g n` whose
word-vectorization determinant polynomial `wordVecDetPoly words` is nonzero. -/
theorem exists_words_wordVecDetPoly_ne_zero {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    ∃ words : (Fin n × Fin n) → (Fin (2 * Nat.clog g n) → Fin g),
      wordVecDetPoly words ≠ 0 := by
  classical
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hclog1 : Nat.clog g 1 = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by omega)).mpr (by simp))
    rw [hclog1, mul_zero]
    refine ⟨fun _ ↦ Fin.elim0, fun hzero ↦ ?_⟩
    have hev := aeval_wordVecDetPoly (fun _ : Fin 1 × Fin 1 ↦ (Fin.elim0 : Fin 0 → Fin g))
      (fun _ : Fin g ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
    rw [hzero, map_zero] at hev
    have hmat : wordVecMatrix (fun _ : Fin g ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (fun _ : Fin 1 × Fin 1 ↦ (Fin.elim0 : Fin 0 → Fin g)) = 1 := by
      ext ⟨i, j⟩ ⟨p, q⟩; fin_cases i; fin_cases j; fin_cases p; fin_cases q
      simp [wordVecMatrix, wordProd_zero]
    rw [hmat, Matrix.det_one] at hev; exact zero_ne_one hev
  · set k := Nat.clog g n
    have hkn : n ≤ g ^ k := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    have hk1 : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega, pow_zero] at hkn; omega
    have hk0 : 0 < g := by omega
    have hlen : 2 * k = k + k := two_mul k
    let eLen : Fin (2 * k) ≃ Fin (k + k) := finCongr hlen
    let words : (Fin n × Fin n) → (Fin (2 * k) → Fin g) :=
      fun p t ↦ heapWords g n k hk0 p (eLen t)
    refine ⟨words, fun hzero ↦ ?_⟩
    let φ : MvPolynomial (Fin g × Fin n × Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
      MvPolynomial.aeval fun x : Fin g × Fin n × Fin n ↦ subVar g n x.1 x.2.1 x.2.2
    have hφ0 : φ (wordVecDetPoly words) = 0 := by rw [hzero, map_zero]
    let M : Matrix (Fin n × Fin n) (Fin n × Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
      Matrix.of fun ij q ↦
        (((List.ofFn (fun t : Fin (k + k) ↦
          symGenMatrix g n (heapWords g n k hk0 q t))).prod).map φ) ij.1 ij.2
    have hdetM : M.det = φ (wordVecDetPoly words) := by
      unfold wordVecDetPoly; rw [AlgHom.map_det]; congr 1; ext ij q
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, symWordProd]
      have hofn : List.ofFn (fun t : Fin (2 * k) ↦ symGenMatrix g n (words q t)) =
          List.ofFn (fun t : Fin (k + k) ↦ symGenMatrix g n (heapWords g n k hk0 q t)) :=
        List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [words, eLen]
      rw [hofn]
    let D_target : (Fin n ⊕ Fin n) →₀ ℕ := ∑ q : Fin n × Fin n, walkDeg (canonGamma g n k q)
    have hprod_mon : ∀ (s : Finset (Fin n × Fin n)) (d : (Fin n × Fin n) → (Fin n ⊕ Fin n) →₀ ℕ),
        (∏ q ∈ s, (MvPolynomial.monomial (d q) (1 : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ)) =
          MvPolynomial.monomial (∑ q ∈ s, d q) 1 := by
      intro s d; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha,
          MvPolynomial.monomial_mul_monomial, mul_one]
    have hM_entry : ∀ p q : Fin n × Fin n,
        M p q = ∑ w : Walk g n k hk0 p q, MvPolynomial.monomial (walkDeg w.1.2) (1 : ℂ) := by
      intro p q
      have hsp := specialized_entry_eq_sum_walks g n k hk0 q (k + k) 0 le_rfl p.1 p.2
      simp only [Nat.add_zero] at hsp
      rw [← Fintype.sum_prod_type'] at hsp
      dsimp only [M, Matrix.of_apply]; rw [hsp, ← Finset.sum_filter]
      let PWalk : (Fin (k + k + 1) → Fin n) × (Fin (k + k) → Fin n ⊕ Fin n) → Prop :=
        fun w ↦ w.1 0 = p.1 ∧ w.1 (Fin.last (k + k)) = p.2 ∧
          ∀ t : Fin (k + k), validStep g n (heapWords g n k hk0 q t)
            (w.1 t.castSucc) (w.1 t.succ) (w.2 t)
      exact Finset.sum_subtype (Finset.univ.filter PWalk)
        (fun w ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
        (fun w ↦ MvPolynomial.monomial (walkDeg w.2) (1 : ℂ))
    have hcoeff : M.det.coeff D_target ≠ 0 := by
      rw [Matrix.det_apply, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_smul, Units.smul_def, zsmul_eq_mul, hM_entry, Fintype.prod_sum,
        hprod_mon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hsingle_perm : ∀ σ : Equiv.Perm (Fin n × Fin n), σ ≠ 1 →
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ W : (q : Fin n × Fin n) → Walk g n k hk0 (σ q) q,
              (if ∑ q : Fin n × Fin n, walkDeg (W q).1.2 = D_target then (1 : ℂ) else 0) = 0 := by
        intro σ hσ
        suffices hsum0 : (∑ W : (q : Fin n × Fin n) → Walk g n k hk0 (σ q) q,
            if ∑ q : Fin n × Fin n, walkDeg (W q).1.2 = D_target then (1 : ℂ) else 0) = 0 by
          rw [hsum0, mul_zero]
        exact Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun hdeg ↦
          hσ (perm_eq_one_of_target_deg g n k hg hk1 hkn σ W hdeg)
      rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ hsingle_perm σ hσ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq, Finset.sum_boole]
      let W₀ : (q : Fin n × Fin n) → Walk g n k hk0 q q :=
        fun q ↦ ⟨(canonZ g n k q, canonGamma g n k q), canon_valid g n k hk0 hk1 hkn q⟩
      have hcard_pos : 0 < (Finset.univ.filter fun W : (q : Fin n × Fin n) → Walk g n k hk0 q q ↦
          ∑ q : Fin n × Fin n, walkDeg (W q).1.2 = D_target).card :=
        Finset.card_pos.mpr ⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    apply hcoeff; rw [hdetM, hφ0]; rfl

end SweepingWords

section GenericWielandt

/-- Equality `Nat.clog g n = ⌈Real.logb g n⌉₊` for integers `g ≥ 2` and `n ≥ 1`. -/
theorem nat_clog_eq_ceil_logb {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    Nat.clog g n = ⌈Real.logb g n⌉₊ := by
  have hg1 : 1 < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlogg : 0 < Real.log g := Real.log_pos hg1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    have hceil : Real.logb g n ≤ (⌈Real.logb g n⌉₊ : ℝ) := Nat.le_ceil _
    rw [Real.logb, div_le_iff₀ hlogg, ← Real.log_pow] at hceil
    have hle_r : (n : ℝ) ≤ ((g ^ ⌈Real.logb g n⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact (Real.log_le_log_iff hn_pos (pow_pos (by linarith) _)).mp hceil
    exact_mod_cast hle_r
  · rw [Nat.ceil_le, Real.logb, div_le_iff₀ hlogg, ← Real.log_pow]
    have hpow : n ≤ g ^ Nat.clog g n := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    have hpow_r : (n : ℝ) ≤ (g : ℝ) ^ Nat.clog g n := by exact_mod_cast hpow
    exact Real.log_le_log hn_pos hpow_r

/-- The set of `g`-tuples `A : Fin g → Matrix (Fin n) (Fin n) ℂ` whose length-`2 * Nat.clog g n`
products fail to span `Matrix (Fin n) (Fin n) ℂ` has Lebesgue measure zero (`2 ≤ g`, `1 ≤ n`). -/
theorem volume_setOf_wordSpan_ne_top_two_mul_clog {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ | wordSpan A (2 * Nat.clog g n) ≠ ⊤} = 0 := by
  obtain ⟨words, hP⟩ := exists_words_wordVecDetPoly_ne_zero hg hn
  refine MeasureTheory.measure_mono_null (fun A hA ↦ ?_)
    (volume_setOf_matrixTuple_poly_eq_zero hP)
  simp only [Set.mem_ofPred_eq, aeval_wordVecDetPoly] at hA ⊢
  by_contra hdet; exact hA (wordSpan_eq_top_of_wordVecMatrix_det_ne_zero hdet)

/-- Existence of a `g`-tuple `A : Fin g → Matrix (Fin n) (Fin n) ℂ` whose products of length
`2 * Nat.clog g n` span `Matrix (Fin n) (Fin n) ℂ` (`2 ≤ g`, `1 ≤ n`). -/
theorem exists_wordSpan_eq_top_two_mul_clog {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    ∃ A : Fin g → Matrix (Fin n) (Fin n) ℂ, wordSpan A (2 * Nat.clog g n) = ⊤ := by
  have hnull := volume_setOf_wordSpan_ne_top_two_mul_clog hg hn
  have huniv : MeasureTheory.volume (Set.univ : Set (Fin g → Matrix (Fin n) (Fin n) ℂ)) ≠ 0 := by
    have hmp := (volume_preserving_matrixTupleCoordEquiv g n).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    simp only [Set.preimage_univ] at hmp
    intro h0; rw [h0] at hmp
    simp [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ] at hmp
    exact pow_ne_zero _ ENNReal.top_ne_zero hmp.symm
  by_contra hall; push Not at hall
  have heq : {A : Fin g → Matrix (Fin n) (Fin n) ℂ | wordSpan A (2 * Nat.clog g n) ≠ ⊤} =
      Set.univ := Set.eq_univ_of_forall hall
  rw [heq] at hnull; exact huniv hnull

/-- **Generic Quantum Wielandt's Inequality**: for `2 ≤ g` and `1 ≤ n`, the set of `g`-tuples
`A : Fin g → Matrix (Fin n) (Fin n) ℂ` that either fail to be a Wie-generating system or have
`wieLength A > 2 * Nat.clog g n` has Lebesgue measure zero. -/
theorem generic_quantum_wielandt {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ¬ IsWieGeneratingSystem A ∨ 2 * Nat.clog g n < wieLength A} = 0 := by
  refine MeasureTheory.measure_mono_null (fun A hA ↦ ?_)
    (volume_setOf_wordSpan_ne_top_two_mul_clog hg hn)
  simp only [Set.mem_ofPred_eq] at hA ⊢
  intro htop
  rcases hA with hnot | hgt
  · exact hnot (⟨2 * Nat.clog g n, htop⟩)
  · exact not_le_of_gt hgt (wieLength_le_of_wordSpan_eq_top htop)

/-- **Generic Quantum Wielandt's Inequality** stated with `⌈Real.logb g n⌉₊`: for `2 ≤ g` and
`1 ≤ n`, the set of `g`-tuples `A : Fin g → Matrix (Fin n) (Fin n) ℂ` with
`¬ IsWieGeneratingSystem A ∨ 2 * ⌈Real.logb g n⌉₊ < wieLength A` has Lebesgue measure zero. -/
theorem generic_quantum_wielandt_clog_real {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ¬ IsWieGeneratingSystem A ∨ 2 * ⌈Real.logb g n⌉₊ < wieLength A} = 0 := by
  simpa only [← nat_clog_eq_ceil_logb hg hn] using generic_quantum_wielandt hg hn

end GenericWielandt

end Papers.arxiv_2301_08241
