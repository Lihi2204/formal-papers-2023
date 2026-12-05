module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.ChainSymmetries
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.OfRowLens
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference

/-!
# Constant $k$-Chains, Grassmannian Permutations, and Schur Polynomials

This module formalizes Bergeron and Sottile's $k$-chain remark from `DualSchubNote.tex:406–412`
(`arXiv:2311.18099`, *Dual Schubert polynomials via a Cauchy identity*):

1. **Constant $k$-chain symmetry**: `labeledChainCount_replicate_eq_sum_lrCoeff` and
   `card_labeledChain_replicate_eq_sum_lrCoeff` specialize `\label{c:chain-symmetry}` to constant
   label lists $(k, \dots, k)$ (`DualSchubNote.tex:409`).
2. **Grassmannian structure of $k$-chains from `1`**: `KBruhatCover.apply_lt_succ_of_ne`,
   `apply_lt_succ_of_kChain`, `kChain_from_one_isGrassmannian`, and
   `kChain_from_one_eq_grassmannianPerm` show that any $v$ reachable from `1` by a $k$-chain has
   at most one right descent (at $k$) and equals `grassmannianPerm μ (k + 1)` for a Young diagram
   $\mu$ with at most $k + 1$ rows and $|\mu| = p$.
3. **Grassmannian Schubert = Schur identity**: `schubertPoly_grassmannianPerm_eq_diagramSchurPoly`
   and `schubertPoly_grassmannianPerm_eq_schurPoly` prove via divided differences and the
   bialternant formula that $\mathfrak{S}_{w_{\mu; m}} = s_\mu(x_0, \dots, x_{m-1})$ whenever
   $\mu.\mathrm{colLen}\,0 \le m$. Consequently `kChain_from_one_schubertPoly_eq_diagramSchurPoly`,
   `kChain_from_one_schubertPoly_isSymmetric`, `pow_sum_X_mul_schubertPoly_eq_sum_kChain`, and
   `schubertPoly_mul_diagramSchurPoly_eq_sum_lrCoeff` connect $k$-chains to multiplication by
   Schur polynomials (`DualSchubNote.tex:411`).

## Main declarations

* `labeledChainCount_replicate_eq_sum_lrCoeff`, `card_labeledChain_replicate_eq_sum_lrCoeff`.
* `KBruhatCover.apply_lt_succ_of_ne`, `kChain_from_one_isGrassmannian`,
  `kChain_from_one_eq_grassmannianPerm`.
* `schubertPoly_grassmannianPerm_eq_diagramSchurPoly`, `schubertPoly_grassmannianPerm_eq_schurPoly`,
  `kChain_from_one_schubertPoly_eq_diagramSchurPoly`, `kChain_from_one_schubertPoly_isSymmetric`.
* `pow_sum_X_mul_schubertPoly_eq_sum_kChain`, `schubertPoly_mul_diagramSchurPoly_eq_sum_lrCoeff`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 3 (`DualSchubNote.tex:406–412`, Bergeron–Sottile $k$-chain remark)
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section KChainSymmetryAndGrassmannian

/-- Specialization of labeled chain symmetry (`DualSchubNote.tex:409`) to constant $k$-chains
`(k, ..., k)`: $|\mathcal{C}_{(k,\dots,k)}(u, w)| =
\sum_v c_{uv}^w |\mathcal{C}_{(k,\dots,k)}(1, v)|$. -/
theorem labeledChainCount_replicate_eq_sum_lrCoeff (A : Type*) [CommRing A]
    (p k : ℕ) (u w : SymmInf) :
    (labeledChainCount (List.replicate p k) u w : A) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w * (labeledChainCount (List.replicate p k) 1 v : A) :=
  labeledChainCount_eq_sum_lrCoeff A (List.replicate p k) u w

/-- Cardinality form of constant $k$-chain symmetry (`DualSchubNote.tex:409`). -/
theorem card_labeledChain_replicate_eq_sum_lrCoeff (A : Type*) [CommRing A]
    (p k : ℕ) (u w : SymmInf) :
    (Fintype.card {C : LabeledChain u w // C.labels = List.replicate p k} : A) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w *
          (Fintype.card {C : LabeledChain 1 v // C.labels = List.replicate p k} : A) :=
  card_labeledChain_eq_sum_lrCoeff A (List.replicate p k) u w

/-- A $k$-Bruhat cover preserves the property of having no right descents away from `k`: if
$u(i) < u(i + 1)$ for all $i \neq k$ and $u \xrightarrow{k} v$, then $v(i) < v(i + 1)$ for all
$i \neq k$. -/
theorem KBruhatCover.apply_lt_succ_of_ne {k : ℕ} {u v : SymmInf} (hcov : KBruhatCover k u v)
    (hinc : ∀ i : ℕ, i ≠ k → (u : Equiv.Perm ℕ) i < (u : Equiv.Perm ℕ) (i + 1)) :
    ∀ i : ℕ, i ≠ k → (v : Equiv.Perm ℕ) i < (v : Equiv.Perm ℕ) (i + 1) := by
  obtain ⟨a, b, hak, hkb, rfl, hlen⟩ := (kBruhatCover_def k u v).mp hcov
  have hab : a < b := by omega
  obtain ⟨huab, hnobet⟩ := (coxeterLength_mul_swapPerm_eq_add_one_iff hab u).mp hlen
  intro i hik
  have hmul : ∀ x : ℕ, ((u * swapPerm a b : SymmInf) : Equiv.Perm ℕ) x =
      (u : Equiv.Perm ℕ) (Equiv.swap a b x) := fun x ↦ by
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_swapPerm]
  rw [hmul i, hmul (i + 1)]
  rcases Nat.lt_or_gt_of_ne hik with hilt | hklt
  · have hib : i ≠ b := by omega
    have hi1b : i + 1 ≠ b := by omega
    by_cases hia : i = a
    · subst hia
      have hii1 : i + 1 ≠ i := by omega
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hii1 hi1b]
      have hlt1 : (u : Equiv.Perm ℕ) i < (u : Equiv.Perm ℕ) (i + 1) := hinc i hik
      have hnot_lt : ¬ (u : Equiv.Perm ℕ) (i + 1) < (u : Equiv.Perm ℕ) b := fun hgt ↦
        hnobet (i + 1) (Nat.lt_succ_self i) (by omega) ⟨hlt1, hgt⟩
      exact lt_of_le_of_ne (not_lt.mp hnot_lt)
        ((u : Equiv.Perm ℕ).injective.ne (by omega : b ≠ i + 1))
    · by_cases hi1a : i + 1 = a
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, hi1a, Equiv.swap_apply_left]
        rw [← hi1a] at huab
        exact (hinc i hik).trans huab
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hi1a hi1b]
        exact hinc i hik
  · have hia : i ≠ a := by omega
    have hi1a : i + 1 ≠ a := by omega
    by_cases hib : i = b
    · subst hib
      have hii1 : i + 1 ≠ i := by omega
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1a hii1]
      exact huab.trans (hinc i hik)
    · by_cases hi1b : i + 1 = b
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, hi1b, Equiv.swap_apply_right]
        have hlt1 : (u : Equiv.Perm ℕ) i < (u : Equiv.Perm ℕ) b := by
          simpa [hi1b] using hinc i hik
        have hnot_lt : ¬ (u : Equiv.Perm ℕ) a < (u : Equiv.Perm ℕ) i := fun hgt ↦
          hnobet i (by omega) (by omega) ⟨hgt, hlt1⟩
        exact lt_of_le_of_ne (not_lt.mp hnot_lt)
          ((u : Equiv.Perm ℕ).injective.ne hia)
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hi1a hi1b]
        exact hinc i hik

/-- Inductive propagation of `KBruhatCover.apply_lt_succ_of_ne` along constant $k$-chains. -/
theorem apply_lt_succ_of_kChain :
    ∀ (p k : ℕ) (u v : SymmInf),
      0 < labeledChainCount (List.replicate p k) u v →
      (∀ i : ℕ, i ≠ k → (u : Equiv.Perm ℕ) i < (u : Equiv.Perm ℕ) (i + 1)) →
      ∀ i : ℕ, i ≠ k → (v : Equiv.Perm ℕ) i < (v : Equiv.Perm ℕ) (i + 1)
  | 0, _, u, v, hcnt, hinc => by
    classical
    rw [List.replicate_zero, labeledChainCount_nil] at hcnt
    split_ifs at hcnt with heq
    · subst heq; exact hinc
    · simp at hcnt
  | p + 1, k, u, v, hcnt, hinc => by
    classical
    rw [List.replicate_succ, labeledChainCount_cons] at hcnt
    have hex : ∃ z ∈ kBruhatCovers k u, labeledChainCount (List.replicate p k) z v ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hsum : (∑ z ∈ kBruhatCovers k u, labeledChainCount (List.replicate p k) z v) = 0 :=
        Finset.sum_eq_zero hnot
      omega
    obtain ⟨z, hz, hz_ne⟩ := hex
    exact apply_lt_succ_of_kChain p k z v (Nat.pos_of_ne_zero hz_ne)
      ((mem_kBruhatCovers_iff.mp hz).apply_lt_succ_of_ne hinc)

/-- Any permutation whose only possible right descent is `k` is `IsGrassmannian`. -/
theorem isGrassmannian_of_forall_ne_lt_succ {k : ℕ} {v : SymmInf}
    (h : ∀ i : ℕ, i ≠ k → (v : Equiv.Perm ℕ) i < (v : Equiv.Perm ℕ) (i + 1)) :
    IsGrassmannian v := by
  rw [isGrassmannian_iff]
  intro i j hi hj
  have hik : i = k := by_contra fun hne ↦ absurd hi (not_lt.mpr (h i hne).le)
  have hjk : j = k := by_contra fun hne ↦ absurd hj (not_lt.mpr (h j hne).le)
  exact hik.trans hjk.symm

/-- Every permutation `v` whose right ascents avoid only `k` equals `grassmannianPerm μ (k + 1)` for
a Young diagram `μ` with `μ.colLen 0 ≤ k + 1`. -/
theorem exists_grassmannianPerm_of_forall_ne_lt_succ {k : ℕ} {v : SymmInf}
    (h : ∀ i : ℕ, i ≠ k → (v : Equiv.Perm ℕ) i < (v : Equiv.Perm ℕ) (i + 1)) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ k + 1 ∧ v = grassmannianPerm μ (k + 1) := by
  have hzero : ∀ i ≥ k + 1, lehmerCode v i = 0 :=
    (forall_ge_ascent_iff_forall_ge_lehmerCode_eq_zero v (k + 1)).mp fun i hi ↦
      coxeterLength_lt_mul_simpleReflection_iff.mpr (h i (by omega))
  have hstep_le : ∀ c : ℕ, c < k → lehmerCode v c ≤ lehmerCode v (c + 1) := fun c hck ↦
    (coxeterLength_mul_simpleReflection_eq_add_one_iff_lehmerCode_le v c).mp
      (coxeterLength_mul_simpleReflection_of_lt (h c (by omega)))
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ k → lehmerCode v a ≤ lehmerCode v b := by
    intro a b hab hbk
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (ih (by omega) (by omega)).trans (hstep_le (a + d) (by omega))
  let f : Fin (k + 1) → ℕ := fun j ↦ lehmerCode v (k - j.1)
  have hf : Antitone f := fun i j hij ↦ hmono (k - j.1) (k - i.1) (by omega) (by omega)
  let μ := YoungDiagram.ofRowLensFin f hf
  refine ⟨μ, YoungDiagram.colLen_zero_ofRowLensFin_le f hf, ?_⟩
  apply lehmerCode_injective
  ext i
  rw [lehmerCode_grassmannianPerm]
  by_cases hik : i < k + 1
  · rw [ite_eq_left hik]
    have hidx : k + 1 - 1 - i < k + 1 := by omega
    have hrow : μ.rowLen (k + 1 - 1 - i) = f ⟨k + 1 - 1 - i, hidx⟩ :=
      YoungDiagram.rowLen_ofRowLensFin f hf ⟨k + 1 - 1 - i, hidx⟩
    rw [hrow]
    dsimp only [f]
    congr 1
    omega
  · rw [ite_eq_right hik, hzero i (by omega)]

/-- Every `v` reachable from `1` by a $k$-chain is $k$-Grassmannian (`DualSchubNote.tex:411`). -/
theorem kChain_from_one_isGrassmannian {p k : ℕ} {v : SymmInf}
    (C : LabeledChain 1 v) (hC : C.labels = List.replicate p k) :
    IsGrassmannian v := by
  have hpos : 0 < labeledChainCount (List.replicate p k) 1 v := by
    rw [← card_labeledChain_eq_labeledChainCount]
    exact Fintype.card_pos_iff.mpr ⟨⟨C, hC⟩⟩
  exact isGrassmannian_of_forall_ne_lt_succ
    (apply_lt_succ_of_kChain p k 1 v hpos fun i _ ↦ by simp)

/-- Every `v` with $|\mathcal{C}_{(k,\dots,k)}(1, v)| > 0$ equals `grassmannianPerm μ (k + 1)`
for a Young diagram `μ` with `μ.colLen 0 ≤ k + 1` (`DualSchubNote.tex:411`). -/
theorem kChain_from_one_eq_grassmannianPerm {p k : ℕ} {v : SymmInf}
    (hcnt : 0 < labeledChainCount (List.replicate p k) 1 v) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ k + 1 ∧ μ.card = p ∧ v = grassmannianPerm μ (k + 1) := by
  have hv := apply_lt_succ_of_kChain p k 1 v hcnt fun i _ ↦ by simp
  obtain ⟨μ, hcol, rfl⟩ := exists_grassmannianPerm_of_forall_ne_lt_succ hv
  have hlen := coxeterLength_eq_of_labeledChainCount_ne_zero (Nat.ne_of_gt hcnt)
  rw [List.length_replicate, coxeterLength_one, zero_add,
    coxeterLength_grassmannianPerm hcol] at hlen
  exact ⟨μ, hcol, hlen, rfl⟩

end KChainSymmetryAndGrassmannian

section GrassmannianSchubertEqSchur

private lemma prod_map_adjDividedDiff_mul_of_isSymmetric {n : ℕ} (ω : List (Fin (n - 1)))
    {g : MvPolynomial (Fin n) ℤ} (hg : g.IsSymmetric) (h : MvPolynomial (Fin n) ℤ) :
    ((ω.map (PaperLib.MvPolynomial.adjDividedDiff ℤ)).prod) (g * h) =
      g * ((ω.map (PaperLib.MvPolynomial.adjDividedDiff ℤ)).prod) h := by
  induction ω generalizing h with
  | nil => simp
  | cons r ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp, ih h,
      PaperLib.MvPolynomial.adjDividedDiff_apply,
      PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq
        (TauCeti.BraidGroup.strand_ne_strandSucc r)
        (by rw [← TauCeti.BraidGroup.transposition_eq_swap]; exact hg _),
      ← PaperLib.MvPolynomial.adjDividedDiff_apply]

private lemma permDividedDiff_revPerm_mul_of_isSymmetric {n : ℕ}
    {g : MvPolynomial (Fin n) ℤ} (hg : g.IsSymmetric) (h : MvPolynomial (Fin n) ℤ) :
    PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n)) (g * h) =
      g * PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n)) h := by
  obtain ⟨ω, hω, hωprod⟩ :=
    (TauCeti.permCoxeterSystem n).exists_isReduced (Fin.revPerm : Equiv.Perm (Fin n))
  rw [hωprod, PaperLib.MvPolynomial.permDividedDiff_wordProd hω]
  exact prod_map_adjDividedDiff_mul_of_isSymmetric ω hg h

private lemma permDividedDiff_revPerm_rename_transposition {n : ℕ}
    (r : Fin (n - 1)) (h : MvPolynomial (Fin n) ℤ) :
    PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n))
        (MvPolynomial.rename (TauCeti.BraidGroup.transposition r) h) =
      -PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n)) h := by
  let u : Equiv.Perm (Fin n) := Fin.revPerm * TauCeti.BraidGroup.transposition r
  have hdesc := (PaperLib.MvPolynomial.isLongest_permCoxeterSystem_revPerm n).isRightDescent r
  have hlen_desc : (TauCeti.permCoxeterSystem n).length u + 1 =
      (TauCeti.permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    dsimp [u]
    rw [← TauCeti.permCoxeterSystem_simple]
    exact (TauCeti.permCoxeterSystem n).isRightDescent_iff.mp hdesc
  have hrev_eq : (Fin.revPerm : Equiv.Perm (Fin n)) = u * TauCeti.BraidGroup.transposition r := by
    dsimp [u]
    rw [mul_assoc, TauCeti.BraidGroup.transposition_mul_self, mul_one]
  have hlen_add : (TauCeti.permCoxeterSystem n).length (u * TauCeti.BraidGroup.transposition r) =
      (TauCeti.permCoxeterSystem n).length u +
        (TauCeti.permCoxeterSystem n).length (TauCeti.BraidGroup.transposition r) := by
    rw [← hrev_eq, ← TauCeti.permCoxeterSystem_simple,
      (TauCeti.permCoxeterSystem n).length_simple]
    exact hlen_desc.symm
  conv_lhs => rw [hrev_eq, ← PaperLib.MvPolynomial.permDividedDiff_mul_of_length_add hlen_add]
  rw [mul_apply_eq_comp, PaperLib.MvPolynomial.permDividedDiff_transposition,
    PaperLib.MvPolynomial.adjDividedDiff_apply, TauCeti.BraidGroup.transposition_eq_swap,
    PaperLib.MvPolynomial.swapDividedDiff_rename_swap_self,
    ← PaperLib.MvPolynomial.adjDividedDiff_apply, map_neg]
  conv_rhs => rw [hrev_eq, ← PaperLib.MvPolynomial.permDividedDiff_mul_of_length_add hlen_add]
  rw [mul_apply_eq_comp, PaperLib.MvPolynomial.permDividedDiff_transposition]

private lemma permDividedDiff_revPerm_rename_perm {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (h : MvPolynomial (Fin n) ℤ) :
    PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n))
        (MvPolynomial.rename τ h) =
      (Equiv.Perm.sign τ : ℤ) •
        PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n)) h := by
  obtain ⟨ω, hω, hωprod⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced τ
  rw [hωprod]
  clear hω hωprod τ
  induction ω generalizing h with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons r ω ih =>
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, Equiv.Perm.coe_mul,
      ← MvPolynomial.rename_rename, permDividedDiff_revPerm_rename_transposition,
      ih, Equiv.Perm.sign_mul, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (TauCeti.BraidGroup.strand_ne_strandSucc r), Units.val_mul,
      Units.val_neg, Units.val_one, neg_one_mul, neg_smul]

private lemma permDividedDiff_revPerm_alternant {n : ℕ} (α : Fin n → ℕ) :
    PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n))
        (TauCeti.alternant (Fin n) ℤ α) =
      (n.factorial : ℤ) •
        PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin n))
          (∏ j : Fin n, MvPolynomial.X j ^ α j) := by
  rw [TauCeti.alternant_eq_sum]
  have hrw : (∑ τ : Equiv.Perm (Fin n),
      Equiv.Perm.sign τ • ∏ i : Fin n, (MvPolynomial.X (τ i) : MvPolynomial (Fin n) ℤ) ^ α i) =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          MvPolynomial.rename τ (∏ j : Fin n, MvPolynomial.X j ^ α j) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_prod]
    simp only [map_pow, MvPolynomial.rename_X, Units.smul_def]
  rw [hrw, map_sum]
  simp_rw [map_smul, permDividedDiff_revPerm_rename_perm, smul_smul]
  have hunit : ∀ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 :=
    fun τ ↦ by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp only [hunit, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast]

private theorem permDividedDiff_revPerm_prod_X_betaNumber {m : ℕ} {μ : YoungDiagram}
    (hm : μ.colLen 0 ≤ m) :
    PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin m))
        (∏ j : Fin m, MvPolynomial.X j ^ (μ.betaNumber m j)) =
      TauCeti.diagramSchurPoly m ℤ μ := by
  have hbi := TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) m μ hm
  have hdiv := congrArg
    (PaperLib.MvPolynomial.permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin m))) hbi
  rw [permDividedDiff_revPerm_mul_of_isSymmetric
      (TauCeti.isSymmetric_diagramSchurPoly m ℤ μ),
    permDividedDiff_revPerm_alternant (fun j : Fin m ↦ μ.betaNumber m j),
    permDividedDiff_revPerm_alternant (fun j : Fin m ↦ m - 1 - (j : ℕ)),
    ← PaperLib.MvPolynomial.staircaseMonomial_def,
    PaperLib.MvPolynomial.permDividedDiff_revPerm_staircaseMonomial, mul_smul_comm, mul_one] at hdiv
  ext e
  have hc := congrArg (fun p : MvPolynomial (Fin m) ℤ ↦ p.coeff e) hdiv
  simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hc
  exact (mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m)) hc).symm

private lemma adjDividedDiff_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {n : ℕ}
    (φ : R₁ →+* R₂) (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R₁) :
    PaperLib.MvPolynomial.adjDividedDiff R₂ r (MvPolynomial.map φ f) =
      MvPolynomial.map φ (PaperLib.MvPolynomial.adjDividedDiff R₁ r f) := by
  rw [PaperLib.MvPolynomial.adjDividedDiff_eq_iff, ← MvPolynomial.map_X (σ := Fin n) φ,
    ← MvPolynomial.map_X (σ := Fin n) φ, ← map_sub, ← map_mul,
    PaperLib.MvPolynomial.mul_adjDividedDiff, map_sub, MvPolynomial.map_rename]

private lemma permDividedDiff_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {n : ℕ}
    (φ : R₁ →+* R₂) (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R₁) :
    PaperLib.MvPolynomial.permDividedDiff R₂ σ (MvPolynomial.map φ f) =
      MvPolynomial.map φ (PaperLib.MvPolynomial.permDividedDiff R₁ σ f) := by
  obtain ⟨ω, hω, rfl⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced σ
  rw [PaperLib.MvPolynomial.permDividedDiff_wordProd hω,
    PaperLib.MvPolynomial.permDividedDiff_wordProd hω]
  clear hω
  induction ω generalizing f with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih f, adjDividedDiff_map]

private lemma splitFinAlgEquiv_rename_finVal (S : Type*) [CommSemiring S] {m : ℕ}
    (f : MvPolynomial (Fin m) S) :
    splitFinAlgEquiv S m (MvPolynomial.rename Fin.val f) = MvPolynomial.map MvPolynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, splitFinAlgEquiv_X_of_lt S i.isLt]

private lemma divDiff_longestPerm_rename_finVal {m : ℕ} (hm : 1 ≤ m)
    (P : MvPolynomial (Fin m) ℤ) :
    divDiff ℤ (longestPerm (m - 1)) (MvPolynomial.rename Fin.val P) =
      MvPolynomial.rename Fin.val (PaperLib.MvPolynomial.permDividedDiff ℤ Fin.revPerm P) := by
  apply (splitFinAlgEquiv ℤ m).injective
  have hmem : longestPerm (m - 1) ∈ symmSubgroup m := by
    have h := longestPerm_mem_symmSubgroup (m - 1)
    rwa [Nat.sub_add_cancel hm] at h
  have hrev : symmSubgroupEquivPermFin m ⟨longestPerm (m - 1), hmem⟩ = Fin.revPerm := by
    apply ofPermFin_injective m
    rw [ofPermFin_symmSubgroupEquivPermFin]
    change longestPerm (m - 1) = ofPermFin m Fin.revPerm
    rw [longestPerm_def, Nat.sub_add_cancel hm]
  rw [splitFinAlgEquiv_divDiff hmem, hrev, splitFinAlgEquiv_rename_finVal,
    splitFinAlgEquiv_rename_finVal, permDividedDiff_map]

private lemma grassmannianPerm_strictMono_lt (μ : YoungDiagram) (m : ℕ) :
    ∀ {a b : ℕ}, a < b → b < m →
      (grassmannianPerm μ m : Equiv.Perm ℕ) a < (grassmannianPerm μ m : Equiv.Perm ℕ) b := by
  intro a b hab hbm
  rw [grassmannianPerm_apply_of_lt μ (hab.trans hbm), grassmannianPerm_apply_of_lt μ hbm]
  have hanti : μ.rowLen (m - 1 - a) ≤ μ.rowLen (m - 1 - b) := μ.rowLen_anti _ _ (by omega)
  omega

private lemma lehmerCode_grassmannianPerm_mul_longestPerm {m : ℕ} (hm : 1 ≤ m)
    (μ : YoungDiagram) :
    ∀ i : ℕ, lehmerCode (grassmannianPerm μ m * longestPerm (m - 1)) i =
      if i < m then μ.betaNumber m i else 0 := by
  set w := grassmannianPerm μ m
  set z := w * longestPerm (m - 1)
  have hz_lt : ∀ j : ℕ, j < m → (z : Equiv.Perm ℕ) j = μ.betaNumber m j := fun j hj ↦ by
    have hj_le : j ≤ m - 1 := by omega
    have hrev : (longestPerm (m - 1) : Equiv.Perm ℕ) j = m - 1 - j :=
      longestPerm_apply_of_le hj_le
    dsimp only [z]
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hrev,
      grassmannianPerm_apply_of_lt μ (by omega : m - 1 - j < m), YoungDiagram.betaNumber_def,
      Nat.add_comm]
    congr 2
    omega
  have hz_ge : ∀ j : ℕ, m ≤ j → (z : Equiv.Perm ℕ) j = (w : Equiv.Perm ℕ) j := fun j hj ↦ by
    dsimp only [z]
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, longestPerm_apply_of_gt (by omega)]
  intro i
  by_cases hi : i < m
  · rw [ite_eq_left hi]
    obtain ⟨N₀, hw₀⟩ := exists_mem_symmSubgroup w
    set N := max N₀ m
    have hwN : w ∈ symmSubgroup N := symmSubgroup_mono (le_max_left _ _) hw₀
    have hlongN : longestPerm (m - 1) ∈ symmSubgroup N :=
      symmSubgroup_mono (by have := le_max_right N₀ m; omega)
        (longestPerm_mem_symmSubgroup (m - 1))
    have hzN : z ∈ symmSubgroup N := mul_mem hwN hlongN
    rw [lehmerCode_apply_eq_card_Ioo hzN i]
    have hsplit : Finset.Ioo i N = Finset.Ioo i m ∪ Finset.Ico m N := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ioo i m) (Finset.Ico m N) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        have := (Finset.mem_Ioo.mp hk1).2
        have := (Finset.mem_Ico.mp hk2).1
        omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have hleft : ((Finset.Ioo i m).filter fun k ↦ (z : Equiv.Perm ℕ) k < (z : Equiv.Perm ℕ) i) =
        Finset.Ioo i m := by
      refine Finset.filter_true_of_mem fun k hk ↦ ?_
      obtain ⟨hik, hkm⟩ := Finset.mem_Ioo.mp hk
      rw [hz_lt k hkm, hz_lt i hi]
      exact μ.betaNumber_lt_betaNumber hik hkm
    have hcard_left : (Finset.Ioo i m).card = m - 1 - i := by
      rw [Nat.card_Ioo]
      omega
    have hright :
        ((Finset.Ico m N).filter fun k ↦ (z : Equiv.Perm ℕ) k < (z : Equiv.Perm ℕ) i).card =
          μ.rowLen i := by
      have hsub : ((Finset.Ico m N).filter fun k ↦ (z : Equiv.Perm ℕ) k < (z : Equiv.Perm ℕ) i) =
          (Finset.Ioo (m - 1 - i) N).filter
            fun k ↦ (w : Equiv.Perm ℕ) k < (w : Equiv.Perm ℕ) (m - 1 - i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨hmk, hkN⟩, hlt⟩
          refine ⟨⟨by omega, hkN⟩, ?_⟩
          rw [hz_ge k hmk] at hlt
          dsimp only [z] at hlt
          rw [Subgroup.coe_mul, Equiv.Perm.mul_apply,
            longestPerm_apply_of_le (by omega : i ≤ m - 1)] at hlt
          exact hlt
        · rintro ⟨⟨hik, hkN⟩, hlt⟩
          have hmk : m ≤ k := by
            by_contra hlt_m
            have hnot := grassmannianPerm_strictMono_lt μ m hik (Nat.lt_of_not_ge hlt_m)
            exact absurd hlt (not_lt.mpr hnot.le)
          refine ⟨⟨hmk, hkN⟩, ?_⟩
          rw [hz_ge k hmk]
          dsimp only [z]
          rw [Subgroup.coe_mul, Equiv.Perm.mul_apply,
            longestPerm_apply_of_le (by omega : i ≤ m - 1)]
          exact hlt
      rw [hsub, ← lehmerCode_apply_eq_card_Ioo hwN (m - 1 - i), lehmerCode_grassmannianPerm,
        ite_eq_left (by omega : m - 1 - i < m)]
      congr 1
      omega
    rw [hleft, hcard_left, hright, YoungDiagram.betaNumber_def]
    omega
  · rw [ite_eq_right hi]
    refine lehmerCode_eq_zero_iff_forall_lt.mpr fun j hij ↦ ?_
    rw [hz_ge i (Nat.le_of_not_lt hi), hz_ge j (by omega)]
    exact grassmannianPerm_strictMono_ge μ m
      (show (⟨i, Nat.le_of_not_lt hi⟩ : {k : ℕ // m ≤ k}) < ⟨j, by omega⟩ from hij)

/-- **Grassmannian Schubert = Schur**: for any Young diagram `μ` with `μ.colLen 0 ≤ m`,
$\mathfrak{S}_{w_{\mu; m}} = s_\mu(x_0, \dots, x_{m-1})$. -/
theorem schubertPoly_grassmannianPerm_eq_diagramSchurPoly (R : Type*) [CommRing R]
    {μ : YoungDiagram} {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    schubertPoly R (grassmannianPerm μ m) =
      MvPolynomial.rename Fin.val (TauCeti.diagramSchurPoly m R μ) := by
  suffices hZ : schubertPoly ℤ (grassmannianPerm μ m) =
      MvPolynomial.rename Fin.val (TauCeti.diagramSchurPoly m ℤ μ) by
    have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hZ
    rwa [map_schubertPoly, MvPolynomial.map_rename, TauCeti.map_diagramSchurPoly] at hmap
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hμ_bot : μ = ⊥ := by
      ext ⟨i, j⟩
      exact ⟨fun hmem ↦ by have := YoungDiagram.lt_colLen_zero_of_mem hmem; omega,
        fun hmem ↦ (YoungDiagram.notMem_bot _ hmem).elim⟩
    subst hμ_bot
    have hw_one : grassmannianPerm ⊥ 0 = 1 := by
      apply lehmerCode_injective
      ext i
      simp
    rw [hw_one, schubertPoly_one, TauCeti.diagramSchurPoly_bot, map_one]
  · set w := grassmannianPerm μ m
    set z := w * longestPerm (m - 1)
    have hz_code := lehmerCode_grassmannianPerm_mul_longestPerm hm_pos μ
    have hz_dom : IsDominant z := by
      rw [isDominant_iff_succ_le]
      intro i
      rw [hz_code (i + 1), hz_code i]
      by_cases hi1 : i + 1 < m
      · rw [ite_eq_left hi1, ite_eq_left (by omega : i < m)]
        exact (μ.betaNumber_lt_betaNumber (Nat.lt_succ_self i) hi1).le
      · rw [ite_eq_right hi1]
        exact Nat.zero_le _
    have hschub_z : schubertPoly ℤ z =
        MvPolynomial.rename Fin.val (∏ j : Fin m, MvPolynomial.X j ^ (μ.betaNumber m j)) := by
      rw [schubertPoly_of_isDominant hz_dom, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset (lehmerCode z) (s := Finset.range m) (fun i hi ↦ by
          rw [Finset.mem_range]
          by_contra hnot
          have := hz_code i
          rw [ite_eq_right hnot] at this
          exact (Finsupp.mem_support_iff.mp hi) this) _ (fun _ _ ↦ by simp),
        map_prod, ← Fin.prod_univ_eq_prod_range (fun i ↦ MvPolynomial.X i ^ (lehmerCode z i)) m]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, MvPolynomial.rename_X, hz_code j.1, ite_eq_left j.2]
    obtain ⟨N₀, hz₀⟩ := exists_mem_symmSubgroup z
    set N := max N₀ m
    have hzN : z ∈ symmSubgroup N := symmSubgroup_mono (le_max_left _ _) hz₀
    have hlen_z : coxeterLength z = coxeterLength w + coxeterLength (longestPerm (m - 1)) := by
      rw [← sum_range_lehmerCode_eq_coxeterLength hzN]
      have hsub : Finset.range m ⊆ Finset.range N := Finset.range_mono (le_max_right N₀ m)
      rw [← Finset.sum_subset hsub fun i _ him ↦ by
          rw [hz_code i, ite_eq_right (Finset.mem_range.not.mp him)],
        ← Fin.sum_univ_eq_sum_range (fun i ↦ lehmerCode z i) m]
      have hsum_beta : (∑ j : Fin m, lehmerCode z j.1) = ∑ j : Fin m, μ.betaNumber m j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hz_code j.1, ite_eq_left j.2]
      rw [hsum_beta, YoungDiagram.sum_betaNumber μ hm, coxeterLength_grassmannianPerm hm,
        coxeterLength_longestPerm, Nat.sub_add_cancel hm_pos,
        Fin.sum_univ_eq_sum_range (fun i ↦ m - 1 - i) m]
      congr 1
      clear hz_dom hschub_z hz₀ hzN hsub hsum_beta hz_code z w μ hm hm_pos N N₀
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        have hstep : ∀ i ∈ Finset.range k, k + 1 - 1 - (i + 1) = k - 1 - i := fun i _ ↦ by omega
        rw [Finset.sum_congr rfl hstep, ih, Nat.sub_zero, Nat.add_sub_cancel,
          Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hdiv : divDiff ℤ (longestPerm (m - 1)) (schubertPoly ℤ z) = schubertPoly ℤ w := by
      rw [divDiff_schubertPoly, longestPerm_inv, show z * longestPerm (m - 1) = w by
        simp [z, mul_assoc], ite_eq_left hlen_z.symm]
    rw [← hdiv, hschub_z, divDiff_longestPerm_rename_finVal hm_pos,
      permDividedDiff_revPerm_prod_X_betaNumber hm]

/-- Partition-indexed form of `schubertPoly_grassmannianPerm_eq_diagramSchurPoly`. -/
theorem schubertPoly_grassmannianPerm_eq_schurPoly (R : Type*) [CommRing R]
    {μ : YoungDiagram} {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    schubertPoly R (grassmannianPerm μ m) =
      MvPolynomial.rename Fin.val (TauCeti.schurPoly (Fin m) R (TauCeti.shapePartition μ)) := by
  rw [TauCeti.schurPoly_fin_shapePartition, schubertPoly_grassmannianPerm_eq_diagramSchurPoly R hm]

end GrassmannianSchubertEqSchur

section BergeronSottileKChains

/-- For every `v` with $|\mathcal{C}_{(k,\dots,k)}(1, v)| > 0$, $\mathfrak{S}_v$ equals the
Schur polynomial $s_\mu(x_0, \dots, x_k)$ of a partition $\mu$ with at most $k + 1$ rows and
$|\mu| = p$ (`DualSchubNote.tex:411`). -/
theorem kChain_from_one_schubertPoly_eq_diagramSchurPoly {p k : ℕ} {v : SymmInf}
    (hcnt : 0 < labeledChainCount (List.replicate p k) 1 v) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ k + 1 ∧ μ.card = p ∧
      v = grassmannianPerm μ (k + 1) ∧
      ∀ (R : Type*) [CommRing R],
        schubertPoly R v = MvPolynomial.rename Fin.val (TauCeti.diagramSchurPoly (k + 1) R μ) := by
  obtain ⟨μ, hcol, hcard, rfl⟩ := kChain_from_one_eq_grassmannianPerm hcnt
  exact ⟨μ, hcol, hcard, rfl, fun R _ ↦ schubertPoly_grassmannianPerm_eq_diagramSchurPoly R hcol⟩

/-- Any $\mathfrak{S}_v$ reached from `1` by a $k$-chain uses only variables $x_0, \dots, x_k$
and is symmetric in $x_0, \dots, x_k$ (`DualSchubNote.tex:411`). -/
theorem kChain_from_one_schubertPoly_isSymmetric (R : Type*) [CommRing R]
    {p k : ℕ} {v : SymmInf} (hcnt : 0 < labeledChainCount (List.replicate p k) 1 v) :
    (∀ i ∈ (schubertPoly R v).vars, i < k + 1) ∧
      ∀ a b : ℕ, a ≤ k → b ≤ k →
        MvPolynomial.rename (Equiv.swap a b) (schubertPoly R v) = schubertPoly R v := by
  obtain ⟨μ, _, _, _, hschub⟩ := kChain_from_one_schubertPoly_eq_diagramSchurPoly hcnt
  rw [hschub R]
  refine ⟨fun i hi ↦ ?_, fun a b ha hb ↦ ?_⟩
  · have hsub := MvPolynomial.vars_rename (Fin.val : Fin (k + 1) → ℕ)
      (TauCeti.diagramSchurPoly (k + 1) R μ) hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
    exact j.2
  · let σ : Equiv.Perm (Fin (k + 1)) :=
      Equiv.swap ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
    have hcomp : Equiv.swap a b ∘ (Fin.val : Fin (k + 1) → ℕ) = Fin.val ∘ σ := by
      funext j
      simp only [Function.comp_apply, σ, Equiv.swap_apply_def]
      split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]
    rw [MvPolynomial.rename_rename, hcomp, ← MvPolynomial.rename_rename,
      TauCeti.isSymmetric_diagramSchurPoly (k + 1) R μ σ]

/-- Bergeron–Sottile $k$-chain product expansion (`DualSchubNote.tex:409–411`): multiplying
$(x_0 + \dots + x_k)^p \cdot \mathfrak{S}_u$ counts $k$-chains from $u$ (`iterated_monk_formula`
at `List.replicate p k`). -/
theorem pow_sum_X_mul_schubertPoly_eq_sum_kChain (R : Type*) [CommRing R]
    (p k : ℕ) (u : SymmInf) :
    (∑ r ∈ Finset.range (k + 1), MvPolynomial.X r : MvPolynomial ℕ R) ^ p * schubertPoly R u =
      ∑ w ∈ (finite_support_labeledChainCount (List.replicate p k) u).toFinset,
        (labeledChainCount (List.replicate p k) u w : MvPolynomial ℕ R) * schubertPoly R w := by
  have hprod : ((List.replicate p k).map fun r ↦ schubertPoly R (simpleReflection r)).prod =
      (∑ r ∈ Finset.range (k + 1), MvPolynomial.X r : MvPolynomial ℕ R) ^ p := by
    rw [List.map_replicate, List.prod_replicate, schubertPoly_simpleReflection]
  rw [← hprod]
  exact iterated_monk_formula R (List.replicate p k) u

/-- Multiplying $\mathfrak{S}_u$ by a Schur polynomial $s_\mu(x_0, \dots, x_{m-1})$
($\mu.\mathrm{colLen}\,0 \le m$) expands via Littlewood–Richardson coefficients of the
Grassmannian permutation $w_{\mu; m}$ (`DualSchubNote.tex:411`). -/
theorem schubertPoly_mul_diagramSchurPoly_eq_sum_lrCoeff (R : Type*) [CommRing R]
    (u : SymmInf) {μ : YoungDiagram} {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    schubertPoly R u * MvPolynomial.rename Fin.val (TauCeti.diagramSchurPoly m R μ) =
      ∑ w ∈ ((schubertPolyBasis R).repr
          (schubertPoly R u * schubertPoly R (grassmannianPerm μ m))).support,
        lrCoeff R u (grassmannianPerm μ m) w • schubertPoly R w := by
  rw [← schubertPoly_grassmannianPerm_eq_diagramSchurPoly R hm]
  exact schubertPoly_mul_eq_sum u (grassmannianPerm μ m)

end BergeronSottileKChains

end Papers.arxiv_2311_18099
