module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02905.Defs
public import Papers.arxiv_2304_02905.BasicGraphProps
public import Papers.arxiv_2304_02905.IlicPrelims
public import Papers.arxiv_2304_02905.AlphaBoundsPrelims

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.Data.ZMod.LocalStructure
import TauCeti.Data.ZMod.FinEquiv

/-!
# Spectral and $A_\alpha$-Energy Bounds for Odd Unitary Addition Cayley Graphs
Propositions 3.2, 3.3, 4.2, and 4.3 (`UACG.tex`) for odd `n ≥ 3`
and `α ∈ [0, 1)` (`[0, 1]` for eigenvalues), with counterexamples and repairs for 3.2, 3.3(1)/(4),
4.2, and 4.3(1)/(3)/(4). -/

public section

open scoped BigOperators Matrix Polynomial
namespace Papers.arxiv_2304_02905

/-! ### 1. Alignment, Diagonal Eigenvalues, Ramanujan Bounds, and Maximum Degrees -/

private lemma multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (g : ι → Multiset α)
    (f : α → β) : Multiset.map f (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.map f (g i) := by
  classical exact Finset.induction_on s (by simp) fun _ _ hi ih ↦ by simp [hi, ih]

private lemma roots_prod_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = Multiset.map f Finset.univ.val := by
  rw [show (∏ i : ι, (Polynomial.X - Polynomial.C (f i))) =
    ((Finset.univ.val.map f).map fun r : ℝ ↦ Polynomial.X - Polynomial.C r).prod by
      rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C]

private lemma diagonal_eigenvalues₀_bounds {n : ℕ} (d : Fin n → ℝ) {a b : ℝ}
    (hd : ∀ j : Fin n, a ≤ d j ∧ d j ≤ b) (hD : (Matrix.diagonal d).IsHermitian)
    (k : Fin (Fintype.card (Fin n))) : a ≤ hD.eigenvalues₀ k ∧ hD.eigenvalues₀ k ≤ b := by
  have hspec := hD.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp
    (((Matrix.charpoly_diagonal d).symm ▸ roots_prod_X_sub_C d) ▸ hspec ▸
      Multiset.mem_map_of_mem _ (Finset.mem_univ k))
  exact hj ▸ hd j

private lemma charpoly_roots_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  have hdiag : c • A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ c * hA.eigenvalues i) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_smul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hcp : (c • A).charpoly = (Matrix.diagonal fun i ↦ c * hA.eigenvalues i).charpoly := by
    rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]; simp
  rw [hcp, Matrix.charpoly_diagonal, roots_prod_X_sub_C,
    show A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val by
      simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues,
    Multiset.map_map]; rfl

private lemma eigenvalues₀_zero_eq_of_roots_max {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) {A : Matrix V V ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hmem : M ∈ A.charpoly.roots) (hle : ∀ r ∈ A.charpoly.roots, r ≤ M) :
    hA.eigenvalues₀ ⟨0, hn⟩ = M := by
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues₀
  have htop := hle _ (hroots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨0, hn⟩ : Fin _)))
  rw [hroots] at hmem; obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
  linarith [hA.eigenvalues₀_antitone (show (⟨0, hn⟩ : Fin _) ≤ k from Nat.zero_le _)]

private lemma reindex_weyl_leftCirculant_diag_bounds {n : ℕ} [NeZero n]
    (G : SimpleGraph (ZMod n)) [DecidableRel G.Adj] (α : ℝ) (s d : Fin n → ℝ) {a b : ℝ}
    (hB : ((1 - α) • Matrix.leftCirculant s).IsHermitian) (hd : ∀ j : Fin n, a ≤ d j ∧ d j ≤ b)
    (hdiag : ∀ i : Fin n, α * (G.degree (ZMod.finEquiv n i) : ℝ) = (1 - α) * s (i + i) + d i)
    (hoff : ∀ i j : Fin n, i ≠ j →
      (if G.Adj (ZMod.finEquiv n i) (ZMod.finEquiv n j) then (1 - α : ℝ) else 0) =
        (1 - α) * s (i + j)) (k : Fin n) :
    hB.eigenvalues₀ ⟨k.1, by simp⟩ + a ≤ G.sortedConvexAdjEigenvalue α ⟨k.1, by simp⟩ ∧
      G.sortedConvexAdjEigenvalue α ⟨k.1, by simp⟩ ≤ hB.eigenvalues₀ ⟨k.1, by simp⟩ + b := by
  let e := (ZMod.finEquiv n).toEquiv.symm
  have hM : (Matrix.reindex e e (G.convexAdjMatrix α)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((G.isSymm_convexAdjMatrix α).submatrix _)
  have hC : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose d)
  have hEq : Matrix.reindex e e (G.convexAdjMatrix α) =
      (1 - α) • Matrix.leftCirculant s + Matrix.diagonal d := by
    ext i j; simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.leftCirculant_apply, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [SimpleGraph.convexAdjMatrix_apply_self]; simp only [↓reduceIte]; exact hdiag i
    · rw [SimpleGraph.convexAdjMatrix_apply_ne _ _ ((ZMod.finEquiv n).injective.ne hij)]
      simp only [hij, ↓reduceIte, add_zero]; exact hoff i j hij
  have hweyl := weyl_eigenvalues₀_fin hEq hM hB hC k (j := 0) (Nat.zero_le _) (by simp)
  have hlo := (diagonal_eigenvalues₀_bounds d hd hC ⟨n - 1 - 0, by
    simp; have := NeZero.pos n; omega⟩).1
  have hhi := (diagonal_eigenvalues₀_bounds d hd hC ⟨0, by simp [NeZero.pos n]⟩).2
  have hget := congrArg (fun l : List ℝ ↦ l[k.1]?) (by
    rw [G.sortedConvexAdjEigenvalue_def, ← hM.sort_roots_charpoly_eq_eigenvalues₀,
      ← (G.isHermitian_convexAdjMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      Matrix.charpoly_reindex] :
    List.ofFn hM.eigenvalues₀ = List.ofFn (G.sortedConvexAdjEigenvalue α))
  simp only [List.getElem?_ofFn, show k.1 < Fintype.card (Fin n) by simp,
    show k.1 < Fintype.card (ZMod n) by simp, ↓reduceDIte] at hget
  simp only [add_zero, tsub_zero] at hweyl hlo hhi; rw [Option.some.inj hget] at hweyl
  exact ⟨by linarith [hweyl.1, hlo], by linarith [hweyl.2, hhi]⟩

private lemma isUnit_two_mul_cast_iff {n : ℕ} [NeZero n] (hodd : Odd n) (i : Fin n) :
    IsUnit (((i + i : Fin n) : ℕ) : ZMod n) ↔ IsUnit ((i : ℕ) : ZMod n) := by
  rw [show (((i + i : Fin n) : ℕ) : ZMod n) = 2 * ((i : ℕ) : ZMod n) by
    rw [← ZMod.finEquiv_apply, map_add, ZMod.finEquiv_apply, two_mul],
    isUnit_two_mul_iff, and_iff_right hodd]

private lemma isUnit_finEquiv_add_iff {n : ℕ} [NeZero n] (i j : Fin n) :
    IsUnit (ZMod.finEquiv n i + ZMod.finEquiv n j) ↔ IsUnit (((i + j : Fin n) : ℕ) : ZMod n) := by
  rw [← map_add, ZMod.finEquiv_apply]

private lemma leftCirculant_smul_top_eig {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) {α M : ℝ} (h1a : 0 ≤ 1 - α)
    (hroots : B.charpoly.roots = {(1 - α) * M} + ∑ k ∈ Finset.Ico 1 ((n + 1) / 2),
      ({(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|,
        -(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|} : Multiset ℝ))
    (hle : ∀ k ∈ Finset.Ico 1 ((n + 1) / 2), |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)| ≤ M) :
    hB.eigenvalues₀ ⟨0, by simp [hn]⟩ = (1 - α) * M := by
  refine eigenvalues₀_zero_eq_of_roots_max (by simp [hn]) hB
    (hroots ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))) fun r hr ↦ ?_
  rw [hroots, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_sum] at hr
  rcases hr with rfl | ⟨k, hk_ico, hk⟩
  · rfl
  · have hram := hle k hk_ico
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> nlinarith [abs_nonneg (ZMod.intRamanujanSum n (k : ℤ) : ℝ)]

private lemma charpoly_roots_smul_leftCirculant_odd {n : ℕ} (hodd : Odd n)
    (α M : ℝ) (s : Fin n → ℝ)
    (h0 : (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) ⟨0, hodd.pos⟩).re = M)
    (hk : ∀ k ∈ Finset.Ico 1 ((n + 1) / 2),
      ‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) ⟨k % n, Nat.mod_lt k hodd.pos⟩‖ =
        |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|) :
    ((1 - α) • Matrix.leftCirculant s).charpoly.roots =
      {(1 - α) * M} + ∑ k ∈ Finset.Ico 1 ((n + 1) / 2),
        ({(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|,
          -(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|} : Multiset ℝ) := by
  rw [charpoly_roots_smul_real
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_leftCirculant s)) (1 - α),
    leftCirculant_spectrum_real_odd hodd s, Multiset.map_add, Multiset.map_singleton,
    multiset_map_finset_sum]
  refine congrArg₂ (· + ·) (by rw [h0]) (Finset.sum_congr rfl fun k hkm ↦ ?_)
  rw [hk k hkm]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    mul_neg, neg_mul]

private lemma charpoly_fromBlocks_zero₁₂ {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix m m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 D).charpoly = A.charpoly * D.charpoly := by
  rw [Matrix.charpoly, show (Matrix.fromBlocks A 0 0 D).charmatrix =
      Matrix.fromBlocks A.charmatrix 0 0 D.charmatrix by
    ext x y; rcases x with i | i <;> rcases y with j | j
    · by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    · simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply]
    · by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij],
    Matrix.det_fromBlocks_zero₁₂]; rfl

private lemma ne_zero_X_sub_mul_X_add (a : ℝ) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C a) ≠ 0 :=
  ((Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_add_C a)).ne_zero

private lemma roots_X_sub_mul_X_add (a : ℝ) :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C a)).roots = {a, -a} := by
  rw [Polynomial.roots_mul (ne_zero_X_sub_mul_X_add a), Polynomial.roots_X_sub_C,
    ← sub_neg_eq_add, ← map_neg Polynomial.C, Polynomial.roots_X_sub_C]; rfl

/-- For every `n ≥ 1` (`[NeZero n]`) and `j : ℤ`, `|c(n, j)| ≤ φ(n)`. -/
theorem abs_intRamanujanSum_le_totient {n : ℕ} [NeZero n] (j : ℤ) :
    |(ZMod.intRamanujanSum n j : ℝ)| ≤ (n.totient : ℝ) := by
  rw [ZMod.intRamanujanSum_eq_holder, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg
    (a := ((n.totient / (n / Int.gcd j n).totient : ℕ) : ℝ)) (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (show |(ArithmeticFunction.moebius _ : ℝ)| ≤ 1 by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one) (Nat.cast_nonneg _)).trans
    (by rw [one_mul]; exact_mod_cast Nat.div_le_self n.totient _)

/-- For `n ≥ 2` and `1 ≤ j < n`, `|c(n, j)| ≤ n - φ(n)`. -/
theorem abs_intRamanujanSum_le_sub_totient {n : ℕ} (hn : 2 ≤ n) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < n) :
    |(ZMod.intRamanujanSum n (j : ℤ) : ℝ)| ≤ (n : ℝ) - (n.totient : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.intRamanujanSum_eq_holder, Int.gcd_natCast_natCast, Int.cast_mul, Int.cast_natCast,
    abs_mul]; set g : ℕ := Nat.gcd j n; set t : ℕ := n / g
  rw [abs_of_nonneg (a := ((n.totient / t.totient : ℕ) : ℝ)) (Nat.cast_nonneg _)]
  have ht_mul : g * t = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right j n)
  have ht_ge2 : 2 ≤ t := by
    have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left j n); by_contra! hlt; nlinarith
  obtain ⟨q, hq, hq_dvd_t⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have hq_sub : q - 1 ≤ t.totient := Nat.totient_prime hq ▸
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hq_dvd_t)
  obtain ⟨k, m, hqm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hqm <| by
    rw [hk0, pow_zero, one_mul] at hnm; exact hnm ▸ hq_dvd_t.trans ⟨g, by rw [mul_comm, ht_mul]⟩
  have hq_phi : q * n.totient ≤ (q - 1) * n := by
    have hpow : q * q ^ (k - 1) = q ^ k := by
      rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
    calc q * n.totient = q ^ k * (q - 1) * m.totient := by
          rw [hnm, Nat.totient_mul ((hq.coprime_iff_not_dvd.mpr hqm).pow_left k),
            Nat.totient_prime_pow hq hk_pos, ← hpow]; ring
      _ ≤ q ^ k * (q - 1) * m := Nat.mul_le_mul_left _ (Nat.totient_le m)
      _ = (q - 1) * n := by rw [hnm]; ring
  have hdivR : ((n.totient / t.totient : ℕ) : ℝ) ≤ (n : ℝ) - (n.totient : ℝ) := by
    rw [← Nat.cast_sub (Nat.totient_le n)]
    exact_mod_cast (Nat.div_le_div_left hq_sub (Nat.sub_pos_of_lt hq.one_lt)).trans
      (Nat.div_le_of_le_mul (by zify [Nat.totient_le n, hq.one_lt.le] at hq_phi ⊢; linarith))
  exact (mul_le_mul_of_nonneg_right (show |(ArithmeticFunction.moebius t : ℝ)| ≤ 1 by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one) (Nat.cast_nonneg _)).trans (by linarith)

/-- Maximum degree of `unitaryAdditionCayleyGraph n` for odd `n ≥ 3`: `n.totient` at `0`. -/
theorem maxDegree_uacg_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (_hodd : Odd n) :
    (unitaryAdditionCayleyGraph n).maxDegree = n.totient := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_of_two_le (by omega)
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_)
    (by simpa [degree_unitaryAdditionCayleyGraph (n := n) (by omega) 0] using
      (unitaryAdditionCayleyGraph n).degree_le_maxDegree 0)
  rw [degree_unitaryAdditionCayleyGraph (by omega) v]; split_ifs <;> omega

/-- Maximum degree of `(unitaryAdditionCayleyGraph n)ᶜ` for odd `n ≥ 3`: `n - n.totient`. -/
theorem maxDegree_uacg_compl_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    (unitaryAdditionCayleyGraph n)ᶜ.maxDegree = n - n.totient := by
  have heven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have h1 : (unitaryAdditionCayleyGraph n)ᶜ.degree 1 = n - n.totient := by
    rw [degree_uacg_compl (by omega) 1,
      ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim heven (· isUnit_one))]
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_)
    (h1 ▸ (unitaryAdditionCayleyGraph n)ᶜ.degree_le_maxDegree 1)
  rw [degree_uacg_compl (by omega) v]; split_ifs <;> omega

private lemma card_edgeFinset_uacg_of_odd_real {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    ((unitaryAdditionCayleyGraph n).edgeFinset.card : ℝ) = ((n : ℝ) - 1) * (n.totient : ℝ) / 2 :=
  by rw [card_edgeFinset_uacg_real (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)]

private lemma card_edgeFinset_uacg_compl_of_odd_real {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) : (((unitaryAdditionCayleyGraph n)ᶜ).edgeFinset.card : ℝ) =
      ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / 2 := by
  have hR : 2 * (((unitaryAdditionCayleyGraph n)ᶜ).edgeFinset.card : ℝ) =
      ((n - 1 : ℕ) : ℝ) * ((n - n.totient : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_uacg_compl hn hodd
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_sub (Nat.totient_le n)] at hR
  linarith

/-! ### 2. Proposition 3.2: $A_\alpha$-Eigenvalue Bounds for Odd $G_n$ -/

/-- Hermiticity of `(1 - α) • leftCirculant 1_{IsUnit}` in `A_\alpha(G_n)`. -/
theorem isHermitian_uacgLeftCirculant (n : ℕ) [NeZero n] (α : ℝ) :
    ((1 - α) • Matrix.leftCirculant
      (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℝ) else 0)).IsHermitian :=
  (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_leftCirculant _)).smul_real (1 - α)

/-- Exact spectrum multiset of `(1 - α) • leftCirculant 1_{IsUnit}` for odd `n`. -/
theorem charpoly_roots_uacgLeftCirculant_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (α : ℝ) :
    ((1 - α) • Matrix.leftCirculant
        (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℝ) else 0)).charpoly.roots =
      {(1 - α) * (n.totient : ℝ)} + ∑ k ∈ Finset.Ico 1 ((n + 1) / 2),
        ({(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|,
          -(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|} : Multiset ℝ) := by
  let s : Fin n → ℝ := fun j ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℝ) else 0
  have hdft : ∀ r : Fin n, Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) r =
      (ZMod.intRamanujanSum n (r.val : ℤ) : ℂ) := fun r ↦ by
    rw [show Complex.ofReal ∘ s = fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0
      by ext j; simp only [Function.comp_apply, s]; split_ifs <;> simp]
    exact unitaryCayleyGraph_eigenvalues_eq_ramanujanSum_val r
  refine charpoly_roots_smul_leftCirculant_odd hodd α (n.totient : ℝ) s ?_ fun k hk ↦ ?_
  · rw [hdft ⟨0, hodd.pos⟩, Fin.val_mk, Nat.cast_zero, ZMod.intRamanujanSum_zero_right]; simp
  · rw [hdft ⟨k % n, Nat.mod_lt k hodd.pos⟩, Fin.val_mk,
      Nat.mod_eq_of_lt (by have := (Finset.mem_Ico.mp hk).2; omega), Complex.norm_intCast]

private lemma charpoly_uacg_three (α : ℝ) :
    ((unitaryAdditionCayleyGraph 3).convexAdjMatrix α).charpoly =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X ^ 2 - Polynomial.C (3 * α) * Polynomial.X +
        Polynomial.C (2 * α ^ 2 - 2 * (1 - α) ^ 2)) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 2 * α else α) else if i = 0 ∨ j = 0 then 1 - α else 0
  have hadj : ∀ a b : Fin 3, a ≠ b → ((unitaryAdditionCayleyGraph 3).Adj ((a : ℕ) : ZMod 3)
      ((b : ℕ) : ZMod 3) ↔ a = 0 ∨ b = 0) := by decide
  have hdeg : ∀ a : Fin 3, (unitaryAdditionCayleyGraph 3).degree ((a : ℕ) : ZMod 3) =
      if a = 0 then 2 else 1 := fun a ↦ by
    simp only [degree_unitaryAdditionCayleyGraph (n := 3) (by omega),
      show (3 : ℕ).totient = 2 by decide, show ¬ Even 3 by decide, false_or]
    fin_cases a <;> [simp; simp; simp [show (2 : ZMod 3) ≠ 0 by decide]]
  have hre : Matrix.reindex (ZMod.finEquiv 3).toEquiv.symm (ZMod.finEquiv 3).toEquiv.symm
      ((unitaryAdditionCayleyGraph 3).convexAdjMatrix α) = M := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rcases eq_or_ne i j with rfl | hij
    · rw [SimpleGraph.convexAdjMatrix_apply_self, ZMod.finEquiv_apply, hdeg i]
      by_cases hi : i = 0 <;> simp [M, hi, mul_comm]
    · rw [SimpleGraph.convexAdjMatrix_apply_ne _ _ ((ZMod.finEquiv 3).injective.ne hij),
        ZMod.finEquiv_apply, ZMod.finEquiv_apply]
      simp only [M, Matrix.of_apply, hij, ↓reduceIte, hadj i j hij]
  rw [← Matrix.charpoly_reindex (ZMod.finEquiv 3).toEquiv.symm, hre,
    Matrix.charpoly, Matrix.det_fin_three]
  simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, or_self, or_true, true_or, map_mul, map_sub, map_pow, map_zero, map_ofNat]; ring

private lemma roots_uacg_three_zero :
    ((unitaryAdditionCayleyGraph 3).convexAdjMatrix (0 : ℝ)).charpoly.roots =
      {0, Real.sqrt 2, -Real.sqrt 2} := by
  have hcp : ((unitaryAdditionCayleyGraph 3).convexAdjMatrix (0 : ℝ)).charpoly = Polynomial.X *
      ((Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X + Polynomial.C (Real.sqrt 2))) := by
    rw [charpoly_uacg_three 0, show (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
      (Polynomial.X + Polynomial.C (Real.sqrt 2)) = Polynomial.X ^ 2 - Polynomial.C 2 by
        rw [mul_comm, ← sq_sub_sq, ← map_pow, Real.sq_sqrt (by norm_num)]]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one]; ring
  rw [hcp, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
    (ne_zero_X_sub_mul_X_add _)), Polynomial.roots_X, roots_X_sub_mul_X_add]; rfl

private lemma sortedConvexAdjEigenvalue_uacg_three_zero :
    (unitaryAdditionCayleyGraph 3).sortedConvexAdjEigenvalue 0 ⟨0, by simp⟩ = Real.sqrt 2 := by
  rw [SimpleGraph.sortedConvexAdjEigenvalue_def]
  refine eigenvalues₀_zero_eq_of_roots_max (by simp) _ (roots_uacg_three_zero ▸ by simp)
    fun r hr ↦ ?_
  simp only [roots_uacg_three_zero, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> linarith [Real.sqrt_nonneg 2]

/-- Counterexample to Proposition 3.2 (`UACG.tex:500`) at `n = 3`, `α = 0`, `k = 1`. -/
theorem prop3_2_printed_counterexample :
    (1 - (0 : ℝ)) * (ZMod.intRamanujanSum 3 1 : ℝ) + 0 * ((3 : ℕ).totient : ℝ) = -1 ∧
      (unitaryAdditionCayleyGraph 3).sortedConvexAdjEigenvalue 0 ⟨0, by simp⟩ = Real.sqrt 2 ∧
      (1 - (0 : ℝ)) * (ZMod.intRamanujanSum 3 1 : ℝ) + 0 * ((3 : ℕ).totient : ℝ) <
        (unitaryAdditionCayleyGraph 3).sortedConvexAdjEigenvalue 0 ⟨0, by simp⟩ := by
  have h1 : (1 - (0 : ℝ)) * (ZMod.intRamanujanSum 3 1 : ℝ) +
      0 * ((3 : ℕ).totient : ℝ) = -1 := by
    rw [ZMod.intRamanujanSum_one_right, ArithmeticFunction.moebius_apply_prime (by decide)]
    norm_num
  exact ⟨h1, sortedConvexAdjEigenvalue_uacg_three_zero, by
    rw [h1, sortedConvexAdjEigenvalue_uacg_three_zero]; linarith [Real.sqrt_nonneg 2]⟩

/-- Repaired Proposition 3.2 (`UACG.tex:500`) via descending Weyl bounds for odd `n ≥ 3`. -/
theorem sortedConvexAdjEigenvalue_uacg_of_odd_bounds {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) (α : ℝ) (k : Fin n) :
    (isHermitian_uacgLeftCirculant n α).eigenvalues₀ ⟨k.1, by simp⟩ + α * (n.totient : ℝ) - 1 ≤
        (unitaryAdditionCayleyGraph n).sortedConvexAdjEigenvalue α ⟨k.1, by simp⟩ ∧
      (unitaryAdditionCayleyGraph n).sortedConvexAdjEigenvalue α ⟨k.1, by simp⟩ ≤
        (isHermitian_uacgLeftCirculant n α).eigenvalues₀ ⟨k.1, by simp⟩ +
          α * (n.totient : ℝ) := by
  have hb := reindex_weyl_leftCirculant_diag_bounds (unitaryAdditionCayleyGraph n) α _
    (fun i ↦ if IsUnit ((i : ℕ) : ZMod n) then α * (n.totient : ℝ) - 1 else α * (n.totient : ℝ))
    (a := α * (n.totient : ℝ) - 1) (b := α * (n.totient : ℝ))
    (isHermitian_uacgLeftCirculant n α)
    (fun j ↦ by split_ifs <;> exact ⟨by linarith, by linarith⟩)
    (fun i ↦ by
      rw [degree_unitaryAdditionCayleyGraph (by omega), ZMod.finEquiv_apply]
      simp only [isUnit_two_mul_cast_iff hodd i, Nat.not_even_iff_odd.mpr hodd, false_or]
      by_cases hi : IsUnit ((i : ℕ) : ZMod n) <;>
        simp [hi, Nat.cast_sub (show 1 ≤ n.totient from Nat.totient_pos.mpr (by omega))]; ring)
    (fun i j hij ↦ by
      simp only [unitaryAdditionCayleyGraph_adj, (ZMod.finEquiv n).injective.ne hij,
        isUnit_finEquiv_add_iff, ne_eq, not_false_eq_true, true_and]; split_ifs <;> ring) k
  exact ⟨by linarith [hb.1], hb.2⟩

/-- Largest $A_\alpha$-eigenvalue bound for odd `n ≥ 3` and `α ∈ [0, 1]`. -/
theorem sortedConvexAdjEigenvalue_uacg_zero_bounds_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (n.totient : ℝ) - 1 ≤
        (unitaryAdditionCayleyGraph n).sortedConvexAdjEigenvalue α ⟨0, by simp; omega⟩ ∧
      (unitaryAdditionCayleyGraph n).sortedConvexAdjEigenvalue α ⟨0, by simp; omega⟩ ≤
        (n.totient : ℝ) := by
  have hb := sortedConvexAdjEigenvalue_uacg_of_odd_bounds hn hodd α ⟨0, by omega⟩
  rw [leftCirculant_smul_top_eig (by omega) (isHermitian_uacgLeftCirculant n α)
    (sub_nonneg.mpr hα.2) (charpoly_roots_uacgLeftCirculant_of_odd hodd α)
    fun k _ ↦ abs_intRamanujanSum_le_totient (n := n) (k : ℤ)] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-! ### 3. Proposition 4.2: $A_\alpha$-Eigenvalue Bounds for Odd $\overline{G_n}$ -/

/-- Hermiticity of `(1 - α) • leftCirculant 1_{¬ IsUnit}` in `A_\alpha(\overline{G_n})`. -/
theorem isHermitian_uacgComplLeftCirculant (n : ℕ) [NeZero n] (α : ℝ) :
    ((1 - α) • Matrix.leftCirculant
      (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (0 : ℝ) else 1)).IsHermitian :=
  (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_leftCirculant _)).smul_real (1 - α)

/-- Exact spectrum multiset of `(1 - α) • leftCirculant 1_{¬ IsUnit}` for odd `n`. -/
theorem charpoly_roots_uacgComplLeftCirculant_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    (α : ℝ) :
    ((1 - α) • Matrix.leftCirculant
        (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (0 : ℝ) else 1)).charpoly.roots =
      {(1 - α) * ((n : ℝ) - (n.totient : ℝ))} + ∑ k ∈ Finset.Ico 1 ((n + 1) / 2),
        ({(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|,
          -(1 - α) * |(ZMod.intRamanujanSum n (k : ℤ) : ℝ)|} : Multiset ℝ) := by
  let s : Fin n → ℝ := fun j ↦ if IsUnit ((j : ℕ) : ZMod n) then (0 : ℝ) else 1
  have hdft : ∀ r : Fin n, Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) r =
      (if r = 0 then (n : ℂ) else 0) - (ZMod.intRamanujanSum n (r.val : ℤ) : ℂ) := fun r ↦ by
    rw [show Complex.ofReal ∘ s = (fun _ : Fin n ↦ (1 : ℂ)) -
          (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0) by
        ext j; simp only [Function.comp_apply, Pi.sub_apply, s]; split_ifs <;> simp,
      Matrix.dftCirculantEigenvalue_sub, Matrix.dftCirculantEigenvalue_const_one,
      unitaryCayleyGraph_eigenvalues_eq_ramanujanSum_val]
  refine charpoly_roots_smul_leftCirculant_odd hodd α ((n : ℝ) - (n.totient : ℝ)) s ?_
    fun k hk ↦ ?_
  · rw [hdft ⟨0, hodd.pos⟩]; simp [ZMod.intRamanujanSum_zero_right]
  · obtain ⟨hk1, hk_lt⟩ := Finset.mem_Ico.mp hk
    have hkn : k < n := by have := hodd.pos; omega
    rw [hdft _, ite_eq_right_iff.mpr fun h0 ↦ by
        have hval := congrArg Fin.val h0; simp [Nat.mod_eq_of_lt hkn] at hval; omega,
      zero_sub, norm_neg, Fin.val_mk, Nat.mod_eq_of_lt hkn, Complex.norm_intCast]

private def uacgFiveComplEquiv : ZMod 5 ≃ Fin 1 ⊕ (Fin 2 ⊕ Fin 2) where
  toFun
    | 0 => .inl 0 | 1 => .inr (.inl 0) | 4 => .inr (.inl 1)
    | 2 => .inr (.inr 0) | 3 => .inr (.inr 1)
  invFun
    | .inl 0 => 0 | .inr (.inl 0) => 1 | .inr (.inl 1) => 4
    | .inr (.inr 0) => 2 | .inr (.inr 1) => 3
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by rcases b with a | (a | a) <;> fin_cases a <;> rfl

private lemma charpoly_uacg_five_compl :
    (((unitaryAdditionCayleyGraph 5)ᶜ).convexAdjMatrix (0 : ℝ)).charpoly =
      Polynomial.X * ((Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1)) ^ 2 := by
  let K₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hK₂ : K₂.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [K₂, Matrix.charmatrix, Matrix.scalar_apply]
    ring
  have h01 : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X := by
    rw [show (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 0) by ext; simp,
      Matrix.charpoly_diagonal, Fintype.prod_unique]; simp
  have hadj : ∀ a b : ZMod 5, ((unitaryAdditionCayleyGraph 5)ᶜ).Adj a b ↔
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by decide
  have hre : Matrix.reindex uacgFiveComplEquiv uacgFiveComplEquiv
      (((unitaryAdditionCayleyGraph 5)ᶜ).convexAdjMatrix (0 : ℝ)) =
      Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks K₂ 0 0 K₂) := by
    ext x y; rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.convexAdjMatrix_zero]
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [K₂, uacgFiveComplEquiv, SimpleGraph.adjMatrix_apply, hadj,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      (split_ifs with h <;> first | rfl | exact absurd h (by decide))
  rw [← Matrix.charpoly_reindex uacgFiveComplEquiv, hre, charpoly_fromBlocks_zero₁₂, h01,
    charpoly_fromBlocks_zero₁₂, hK₂, sq]

/-- Counterexample to Proposition 4.2 (`UACG.tex:658`) at `n = 5`, `α = 0`, `k = 2`. -/
theorem prop4_2_printed_counterexample :
    (1 - (0 : ℝ)) * (ZMod.intRamanujanSum 5 2 : ℝ) +
        (0 : ℝ) * (5 : ℝ) - (0 : ℝ) * ((5 : ℕ).totient : ℝ) = -1 ∧
      ((unitaryAdditionCayleyGraph 5)ᶜ).sortedConvexAdjEigenvalue 0 ⟨1, by simp⟩ = 1 ∧
      (1 - (0 : ℝ)) * (ZMod.intRamanujanSum 5 2 : ℝ) +
          (0 : ℝ) * (5 : ℝ) - (0 : ℝ) * ((5 : ℕ).totient : ℝ) <
        ((unitaryAdditionCayleyGraph 5)ᶜ).sortedConvexAdjEigenvalue 0 ⟨1, by simp⟩ := by
  have h1 : (1 - (0 : ℝ)) * (ZMod.intRamanujanSum 5 2 : ℝ) +
      (0 : ℝ) * (5 : ℝ) - (0 : ℝ) * ((5 : ℕ).totient : ℝ) = -1 := by
    rw [ZMod.intRamanujanSum_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime (by decide)]; norm_num
  have hroots : (((unitaryAdditionCayleyGraph 5)ᶜ).convexAdjMatrix (0 : ℝ)).charpoly.roots =
      ({1, 1, 0, -1, -1} : Multiset ℝ) := by
    rw [charpoly_uacg_five_compl, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      (pow_ne_zero 2 (ne_zero_X_sub_mul_X_add 1))), Polynomial.roots_X,
      Polynomial.roots_pow, roots_X_sub_mul_X_add]
    refine Multiset.ext.mpr fun r ↦ ?_; simp only [Multiset.count_add, Multiset.count_nsmul,
      Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
  have hperm : ({1, 1, 0, -1, -1} : Multiset ℝ).sort (· ≥ ·) = [1, 1, 0, -1, -1] := by
    change (([1, 1, 0, -1, -1] : List ℝ) : Multiset ℝ).sort (· ≥ ·) = [1, 1, 0, -1, -1]
    rw [Multiset.coe_sort]; refine List.mergeSort_eq_self (r := (· ≥ ·)) ?_
    simp only [List.pairwise_cons, List.forall_mem_cons, List.Pairwise.nil, and_true]; norm_num
  have hsort := (((unitaryAdditionCayleyGraph 5)ᶜ).isHermitian_convexAdjMatrix 0
    ).sort_roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.re_to_real, Multiset.map_id', hroots, hperm] at hsort
  have hget := congrArg (fun l : List ℝ ↦ l[1]?) hsort
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_ofFn,
    show 1 < Fintype.card (ZMod 5) by simp, ↓reduceDIte] at hget
  rw [← ((unitaryAdditionCayleyGraph 5)ᶜ).sortedConvexAdjEigenvalue_def] at hget
  exact ⟨h1, (Option.some.inj hget).symm, by rw [h1, (Option.some.inj hget).symm]; norm_num⟩

/-- Repaired Proposition 4.2 (`UACG.tex:658`) via descending Weyl bounds for odd `n ≥ 3`. -/
theorem sortedConvexAdjEigenvalue_uacg_compl_of_odd_bounds {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) (α : ℝ) (k : Fin n) :
    (isHermitian_uacgComplLeftCirculant n α).eigenvalues₀ ⟨k.1, by simp⟩ +
          α * ((n : ℝ) - (n.totient : ℝ)) - 1 ≤
        ((unitaryAdditionCayleyGraph n)ᶜ).sortedConvexAdjEigenvalue α ⟨k.1, by simp⟩ ∧
      ((unitaryAdditionCayleyGraph n)ᶜ).sortedConvexAdjEigenvalue α ⟨k.1, by simp⟩ ≤
        (isHermitian_uacgComplLeftCirculant n α).eigenvalues₀ ⟨k.1, by simp⟩ +
          α * ((n : ℝ) - (n.totient : ℝ)) := by
  have hb := reindex_weyl_leftCirculant_diag_bounds (unitaryAdditionCayleyGraph n)ᶜ α _
    (fun i ↦ if IsUnit ((i : ℕ) : ZMod n) then α * ((n : ℝ) - (n.totient : ℝ))
      else α * ((n : ℝ) - (n.totient : ℝ)) - 1)
    (a := α * ((n : ℝ) - (n.totient : ℝ)) - 1) (b := α * ((n : ℝ) - (n.totient : ℝ)))
    (isHermitian_uacgComplLeftCirculant n α)
    (fun j ↦ by split_ifs <;> exact ⟨by linarith, by linarith⟩)
    (fun i ↦ by
      rw [degree_uacg_compl (by omega), ZMod.finEquiv_apply]
      simp only [isUnit_two_mul_cast_iff hodd i, Nat.not_even_iff_odd.mpr hodd, false_or]
      by_cases hi : IsUnit ((i : ℕ) : ZMod n)
      · simp [hi, Nat.cast_sub (Nat.totient_lt n (by omega)).le]
      · have h2 : n.totient ≤ n - 1 := by have := Nat.totient_lt n (by omega); omega
        simp [hi, Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ n by omega)]; ring)
    (fun i j hij ↦ by
      simp only [SimpleGraph.compl_adj, unitaryAdditionCayleyGraph_adj,
        (ZMod.finEquiv n).injective.ne hij, isUnit_finEquiv_add_iff, ne_eq, not_false_eq_true,
        true_and]; split_ifs <;> ring) k
  exact ⟨by linarith [hb.1], hb.2⟩

/-- Largest-eigenvalue bound (`k = 1`) in Proposition 4.2 (`UACG.tex:658`) for odd `n ≥ 3`. -/
theorem sortedConvexAdjEigenvalue_uacg_compl_top_bounds {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ) - (n.totient : ℝ) - 1 ≤
        ((unitaryAdditionCayleyGraph n)ᶜ).sortedConvexAdjEigenvalue α ⟨0, by simp; omega⟩ ∧
      ((unitaryAdditionCayleyGraph n)ᶜ).sortedConvexAdjEigenvalue α ⟨0, by simp; omega⟩ ≤
        (n : ℝ) - (n.totient : ℝ) := by
  have hb := sortedConvexAdjEigenvalue_uacg_compl_of_odd_bounds hn hodd α ⟨0, by omega⟩
  rw [leftCirculant_smul_top_eig (by omega) (isHermitian_uacgComplLeftCirculant n α)
    (sub_nonneg.mpr hα.2) (charpoly_roots_uacgComplLeftCirculant_of_odd hodd α)
    fun k hk ↦ abs_intRamanujanSum_le_sub_totient (by omega) (Finset.mem_Ico.mp hk).1
      (by have := (Finset.mem_Ico.mp hk).2; omega)] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-! ### 4. Proposition 3.3: $A_\alpha$-Energy Bounds for Odd $G_n$ -/

private lemma alphaEnergy_uacg_three_zero :
    alphaEnergy (unitaryAdditionCayleyGraph 3) 0 = 2 * Real.sqrt 2 := by
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, SimpleGraph.convexAdjSpectrum_def,
    SimpleGraph.convexAdjCharpoly_def, roots_uacg_three_zero]
  simp only [zero_mul, mul_zero, zero_div, sub_zero, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, abs_zero, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg 2)]; ring

private lemma alphaEnergy_uacg_three_half :
    alphaEnergy (unitaryAdditionCayleyGraph 3) (1 / 2) = 5 / 3 := by
  have hcp : ((unitaryAdditionCayleyGraph 3).convexAdjMatrix (1 / 2)).charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
        (Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ))) := by
    rw [charpoly_uacg_three (1 / 2), show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num,
      show 2 * (1 / 2 : ℝ) ^ 2 - 2 * (1 - 1 / 2) ^ 2 = 0 by norm_num, map_zero, add_zero]; ring
  have hne : (Polynomial.X : ℝ[X]) * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hm : ((unitaryAdditionCayleyGraph 3).edgeFinset.card : ℝ) = 2 := by
    rw [card_edgeFinset_uacg_of_odd_real (n := 3) (by omega) (by decide),
      show (3 : ℕ).totient = 2 by decide]; norm_num
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, SimpleGraph.convexAdjSpectrum_def,
    SimpleGraph.convexAdjCharpoly_def, hcp,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hne),
    Polynomial.roots_X_sub_C, Polynomial.roots_mul hne, Polynomial.roots_X,
    Polynomial.roots_X_sub_C, hm, ZMod.card]
  simp only [Nat.cast_ofNat]; norm_num

/-- Counterexample to printed Proposition 3.3(1) (`UACG.tex:545`) at `n = 3`, `α = 0`. -/
theorem prop3_3_part1_printed_counterexample :
    let rhs : ℝ := Real.sqrt (((3 : ℕ).totient : ℝ) / (3 : ℝ) *
      ((0 : ℝ) ^ 2 * (((3 : ℕ).totient : ℝ) * (3 * (3 : ℝ) ^ 2 - 4 * (3 : ℝ) - 1) + 2 * (3 : ℝ)) +
        (1 - 2 * (0 : ℝ)) * ((3 : ℝ) - 1) * 2 * (3 : ℝ) * ((3 : ℕ).totient : ℝ)))
    alphaEnergy (unitaryAdditionCayleyGraph 3) 0 = 2 * Real.sqrt 2 ∧
      rhs = 4 ∧ alphaEnergy (unitaryAdditionCayleyGraph 3) 0 < rhs := by
  intro rhs; have hrhs : rhs = 4 := by
    dsimp only [rhs]; rw [show (3 : ℕ).totient = 2 by decide]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨alphaEnergy_uacg_three_zero, hrhs, by
    rw [alphaEnergy_uacg_three_zero, hrhs]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]⟩

/-- Repaired Proposition 3.3(1) for odd `n ≥ 3` and `α ∈ [0, 1)` (from `bou1_part1_repaired`). -/
theorem uacg_alphaEnergy_ge_part1_repaired {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Real.sqrt (2 * (α ^ 2 * ((n.totient : ℝ) ^ 2 * ((n : ℝ) - 2) + (n.totient : ℝ)) +
        (1 - α) ^ 2 * ((n : ℝ) - 1) * (n.totient : ℝ) -
        α ^ 2 * ((n : ℝ) - 1) ^ 2 * (n.totient : ℝ) ^ 2 / (n : ℝ))) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n) α := by
  refine (Real.sqrt_le_sqrt (le_of_eq ?_)).trans (bou1_part1_repaired _ α)
  rw [ZMod.card, firstZagrebIndex_uacg_of_odd hn hodd, card_edgeFinset_uacg_of_odd_real hn hodd]
  ring

/-- Proposition 3.3(2) (`UACG.tex:547`) for odd `n ≥ 3` and `α ∈ [0, 1)`. -/
theorem uacg_alphaEnergy_ge_part2 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) 1) :
    2 * (1 - α) * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n) α := by
  refine le_trans ?_ (bou1_part2 (unitaryAdditionCayleyGraph n) α)
  rw [ZMod.card, card_edgeFinset_uacg_of_odd_real hn hodd]; ring_nf; rfl

/-- Sharp Proposition 3.3(3) for odd `n ≥ 3` and `α ∈ [0, 1)` (from `bou1_part3`). -/
theorem uacg_alphaEnergy_ge_part3_sharp {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    2 * Real.sqrt ((n.totient : ℝ) * ((n.totient : ℝ) * ((n : ℝ) - 2) + 1) / (n : ℝ)) -
        2 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n) α := by
  refine le_trans ?_ (bou1_part3 (unitaryAdditionCayleyGraph n) hα.1)
  rw [ZMod.card, firstZagrebIndex_uacg_of_odd hn hodd, card_edgeFinset_uacg_of_odd_real hn hodd,
    show (n.totient : ℝ) ^ 2 * ((n : ℝ) - 2) + (n.totient : ℝ) =
      (n.totient : ℝ) * ((n.totient : ℝ) * ((n : ℝ) - 2) + 1) by ring,
    show 4 * α * (((n : ℝ) - 1) * (n.totient : ℝ) / 2) / (n : ℝ) =
      2 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) by ring]

/-- Paper's Proposition 3.3(3) (`UACG.tex:549`) for odd `n ≥ 3` and `α ∈ [0, 1)`. -/
theorem uacg_alphaEnergy_ge_part3_paper {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Real.sqrt ((n.totient : ℝ) * ((n.totient : ℝ) * ((n : ℝ) - 2) + 1) / (n : ℝ)) -
        4 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n) α := by
  have hsharp := uacg_alphaEnergy_ge_part3_sharp hn hodd hα
  have hrem : 0 ≤ 2 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
    have : 0 ≤ α := hα.1; positivity
  linarith [Real.sqrt_nonneg ((n.totient : ℝ) * ((n.totient : ℝ) * ((n : ℝ) - 2) + 1) / (n : ℝ)),
    show 4 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) =
      2 * (2 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ)) by ring]

/-- Counterexample to printed Proposition 3.3(4) (`UACG.tex:551`) at `n = 3`, `α = 1 / 2`. -/
theorem prop3_3_part4_printed_counterexample :
    let rhs : ℝ := (1 / 2 : ℝ) * (((3 : ℕ).totient : ℝ) + 1) +
      Real.sqrt ((1 / 2 : ℝ) ^ 2 * (((3 : ℕ).totient : ℝ) + 1) ^ 2 +
        4 * ((3 : ℕ).totient : ℝ) * (1 - (1 / 2 : ℝ))) -
      2 * (1 / 2 : ℝ) * ((3 : ℝ) - 1) * ((3 : ℕ).totient : ℝ) / (3 : ℝ)
    alphaEnergy (unitaryAdditionCayleyGraph 3) (1 / 2) = 5 / 3 ∧
      rhs = 8 / 3 ∧ alphaEnergy (unitaryAdditionCayleyGraph 3) (1 / 2) < rhs := by
  intro rhs; have hrhs : rhs = 8 / 3 := by
    dsimp only [rhs]; rw [show (3 : ℕ).totient = 2 by decide]; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨alphaEnergy_uacg_three_half, hrhs, by linarith [alphaEnergy_uacg_three_half]⟩

/-- Repaired Proposition 3.3(4) (`UACG.tex:551`) for odd `n ≥ 3` and `α ∈ [0, 1)`. -/
theorem uacg_alphaEnergy_ge_part4_repaired {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    α * ((n.totient : ℝ) + 1) +
        Real.sqrt (α ^ 2 * ((n.totient : ℝ) + 1) ^ 2 + 4 * (n.totient : ℝ) * (1 - 2 * α)) -
        2 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n) α := by
  have hmax := maxDegree_uacg_of_odd hn hodd
  have h := bou1_part4 (unitaryAdditionCayleyGraph n)
    (by rw [hmax]; exact Nat.totient_pos.mpr (by omega)) hα.1 hα.2.le
  rw [ZMod.card, hmax, card_edgeFinset_uacg_of_odd_real hn hodd,
    show 4 * α * (((n : ℝ) - 1) * (n.totient : ℝ) / 2) / (n : ℝ) =
      2 * α * ((n : ℝ) - 1) * (n.totient : ℝ) / (n : ℝ) by ring] at h; exact h

/-- Proposition 3.3(5) (`UACG.tex:553`) for odd `n ≥ 3` and `α ∈ [0, 1)`. -/
theorem uacg_alphaEnergy_le_part5 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (unitaryAdditionCayleyGraph n) α ≤
      Real.sqrt ((n.totient : ℝ) *
        ((n : ℝ) ^ 2 * (1 - α) ^ 2 - (n : ℝ) + 2 * α * (n : ℝ) - α ^ 2 * (n.totient : ℝ))) := by
  refine (alphaEnergy_le_bou5 (unitaryAdditionCayleyGraph n) α).trans (le_of_eq ?_)
  congr 1; rw [ZMod.card, firstZagrebIndex_uacg_of_odd hn hodd,
    card_edgeFinset_uacg_of_odd_real hn hodd]; ring

/-! ### 5. Proposition 4.3: $A_\alpha$-Energy Bounds for Odd $\overline{G_n}$ -/

private lemma alphaEnergy_uacg_compl_three_zero :
    alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 = 2 := by
  have hadj : ∀ a b : Fin 3, ((unitaryAdditionCayleyGraph 3)ᶜ).Adj ((a : ℕ) : ZMod 3)
      ((b : ℕ) : ZMod 3) ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  have hre : Matrix.reindex (ZMod.finEquiv 3).toEquiv.symm (ZMod.finEquiv 3).toEquiv.symm
      (((unitaryAdditionCayleyGraph 3)ᶜ).convexAdjMatrix (0 : ℝ)) = M := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ZMod.finEquiv_apply,
      SimpleGraph.convexAdjMatrix_zero, SimpleGraph.adjMatrix_apply, hadj, M, Matrix.of_apply]
  have hcp : (((unitaryAdditionCayleyGraph 3)ᶜ).convexAdjMatrix (0 : ℝ)).charpoly = Polynomial.X *
      ((Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C 1)) := by
    rw [← Matrix.charpoly_reindex (ZMod.finEquiv 3).toEquiv.symm, hre, Matrix.charpoly,
      Matrix.det_fin_three]
    simp only [M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, and_true, and_false, or_true, or_false, or_self, map_zero, map_one]; ring
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, SimpleGraph.convexAdjSpectrum_def,
    SimpleGraph.convexAdjCharpoly_def, hcp,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (ne_zero_X_sub_mul_X_add 1)),
    Polynomial.roots_X, roots_X_sub_mul_X_add]
  simp only [zero_mul, mul_zero, zero_div, sub_zero]; norm_num

private lemma uacg_compl_three_zero_ce {rhs : ℝ} (hrhs : rhs = 2 * Real.sqrt 3) :
    alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 = 2 ∧
      rhs = 2 * Real.sqrt 3 ∧ alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 < rhs :=
  ⟨alphaEnergy_uacg_compl_three_zero, hrhs, by
    rw [alphaEnergy_uacg_compl_three_zero, hrhs]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]⟩

/-- Counterexample to printed Proposition 4.3(1) (`UACG.tex:706`) at `n = 3`, `α = 0`. -/
theorem prop4_3_part1_printed_counterexample :
    let rhs : ℝ := Real.sqrt (((3 : ℝ) - ((3 : ℕ).totient : ℝ)) *
      ((0 : ℝ) ^ 2 * ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) * ((3 : ℝ) ^ 2 + 2 * (3 : ℝ) - 2) +
        2 * (3 : ℝ) * (0 : ℝ) ^ 2 * (2 * ((3 : ℕ).totient : ℝ) + (3 : ℝ) - 1) +
        2 * (3 : ℝ) * ((3 : ℝ) - 1) * (1 - 2 * (0 : ℝ))) +
      2 * (3 : ℝ) * (0 : ℝ) ^ 2 * ((3 : ℕ).totient : ℝ))
    alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 = 2 ∧
      rhs = 2 * Real.sqrt 3 ∧ alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 < rhs := by
  refine uacg_compl_three_zero_ce ?_; rw [show (3 : ℕ).totient = 2 by decide]; norm_num
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Repaired Proposition 4.3(1) for odd `n ≥ 3` and `α ∈ [0, 1)` (from `bou1_part1_repaired`). -/
theorem uacg_compl_alphaEnergy_ge_part1_repaired {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Real.sqrt (2 * (α ^ 2 * (((n : ℝ) - (n.totient : ℝ)) ^ 2 * ((n : ℝ) - 2) +
          ((n : ℝ) - (n.totient : ℝ))) +
        (1 - α) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) -
        α ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - (n.totient : ℝ)) ^ 2 / (n : ℝ))) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n)ᶜ α := by
  refine (Real.sqrt_le_sqrt (le_of_eq ?_)).trans (bou1_part1_repaired _ α)
  rw [ZMod.card, firstZagrebIndex_uacg_compl_of_odd_eq hn hodd,
    card_edgeFinset_uacg_compl_of_odd_real hn hodd]; ring

/-- Proposition 4.3(2) (`UACG.tex:708`) for odd `n ≥ 3` and `α ∈ [0, 1)`. -/
theorem uacg_compl_alphaEnergy_ge_part2 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) 1) :
    2 * (1 - α) * ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n)ᶜ α := by
  refine le_trans ?_ (bou1_part2 (unitaryAdditionCayleyGraph n)ᶜ α)
  rw [ZMod.card, card_edgeFinset_uacg_compl_of_odd_real hn hodd]; ring_nf; rfl

/-- Counterexample to printed Proposition 4.3(3) (`UACG.tex:710`) at `n = 3`, `α = 0`. -/
theorem prop4_3_part3_printed_counterexample :
    let rhs : ℝ := 2 * Real.sqrt (((3 : ℝ) - ((3 : ℕ).totient : ℝ)) ^ 2 +
        ((3 : ℕ).totient : ℝ) * (2 * ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) + 1) / (3 : ℝ)) -
      2 * (0 : ℝ) * ((3 : ℝ) - 1) * ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) / (3 : ℝ)
    alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 = 2 ∧
      rhs = 2 * Real.sqrt 3 ∧ alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 < rhs := by
  refine uacg_compl_three_zero_ce ?_; rw [show (3 : ℕ).totient = 2 by decide]; norm_num

/-- Repaired Proposition 4.3(3) for odd `n ≥ 3` and `α ∈ [0, 1)` (from `bou1_part3`). -/
theorem uacg_compl_alphaEnergy_ge_part3_repaired {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    2 * Real.sqrt (((n : ℝ) - (n.totient : ℝ)) *
          (((n : ℝ) - (n.totient : ℝ)) * ((n : ℝ) - 2) + 1) / (n : ℝ)) -
        2 * α * ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n)ᶜ α := by
  refine le_trans ?_ (bou1_part3 (unitaryAdditionCayleyGraph n)ᶜ hα.1)
  rw [ZMod.card, firstZagrebIndex_uacg_compl_of_odd_eq hn hodd,
    card_edgeFinset_uacg_compl_of_odd_real hn hodd,
    show ((n : ℝ) - (n.totient : ℝ)) ^ 2 * ((n : ℝ) - 2) + ((n : ℝ) - (n.totient : ℝ)) =
      ((n : ℝ) - (n.totient : ℝ)) * (((n : ℝ) - (n.totient : ℝ)) * ((n : ℝ) - 2) + 1) by ring,
    show 4 * α * (((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / 2) / (n : ℝ) =
      2 * α * ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / (n : ℝ) by ring]

/-- Counterexample to printed Proposition 4.3(4) (`UACG.tex:712`) at `n = 3`, `α = 0`. -/
theorem prop4_3_part4_printed_counterexample :
    let rhs : ℝ := (0 : ℝ) * (((3 : ℕ).totient : ℝ) + 4) - (3 : ℝ) * (0 : ℝ) -
      2 * (0 : ℝ) * ((3 : ℕ).totient : ℝ) / (3 : ℝ) +
      Real.sqrt (((3 : ℝ) - ((3 : ℕ).totient : ℝ) + 2) *
        ((0 : ℝ) ^ 2 * ((3 : ℝ) - ((3 : ℕ).totient : ℝ) + 2) + 4 * (1 - 2 * (0 : ℝ))))
    alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 = 2 ∧
      rhs = 2 * Real.sqrt 3 ∧ alphaEnergy (unitaryAdditionCayleyGraph 3)ᶜ 0 < rhs := by
  refine uacg_compl_three_zero_ce ?_; rw [show (3 : ℕ).totient = 2 by decide]; norm_num
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Repaired Proposition 4.3(4) for odd `n ≥ 3` and `α ∈ [0, 1)` (from `bou1_part4`). -/
theorem uacg_compl_alphaEnergy_ge_part4_repaired {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    α * ((n : ℝ) - (n.totient : ℝ) + 1) +
        Real.sqrt (α ^ 2 * ((n : ℝ) - (n.totient : ℝ) + 1) ^ 2 +
          4 * ((n : ℝ) - (n.totient : ℝ)) * (1 - 2 * α)) -
        2 * α * ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / (n : ℝ) ≤
      alphaEnergy (unitaryAdditionCayleyGraph n)ᶜ α := by
  have hmax := maxDegree_uacg_compl_of_odd hn hodd; have hlt := Nat.totient_lt n (by omega)
  have h := bou1_part4 (unitaryAdditionCayleyGraph n)ᶜ (by rw [hmax]; omega) hα.1 hα.2.le
  rw [ZMod.card, hmax, Nat.cast_sub hlt.le, card_edgeFinset_uacg_compl_of_odd_real hn hodd,
    show 4 * α * (((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / 2) / (n : ℝ) =
      2 * α * ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) / (n : ℝ) by ring] at h; exact h

/-- Sharp Proposition 4.3(5) for odd `n ≥ 3` and `α ∈ [0, 1)` (from `bou5`). -/
theorem uacg_compl_alphaEnergy_le_part5_sharp {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (unitaryAdditionCayleyGraph n)ᶜ α ≤
      Real.sqrt (((n : ℝ) - (n.totient : ℝ)) *
        ((n : ℝ) ^ 2 * (1 - α) ^ 2 - (n : ℝ) + 2 * α * (n : ℝ) -
          α ^ 2 * ((n : ℝ) - (n.totient : ℝ)))) := by
  refine (alphaEnergy_le_bou5 (unitaryAdditionCayleyGraph n)ᶜ α).trans (le_of_eq ?_)
  congr 1; rw [ZMod.card, firstZagrebIndex_uacg_compl_of_odd_eq hn hodd,
    card_edgeFinset_uacg_compl_of_odd_real hn hodd]; ring

/-- Paper's Proposition 4.3(5) (`UACG.tex:716`, `p := φ(n)`) for odd `n ≥ 3` and `α ∈ [0, 1)`. -/
theorem uacg_compl_alphaEnergy_le_part5_paper {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (unitaryAdditionCayleyGraph n)ᶜ α ≤
      Real.sqrt (α ^ 2 * (n : ℝ) ^ 4 +
        (n : ℝ) ^ 3 * (-3 * α + 2 * (n.totient : ℝ) + 3) -
        (n : ℝ) ^ 2 * (1 + (n.totient : ℝ)) * (2 * α ^ 2 + (1 - α) ^ 2) +
        (n : ℝ) * (n.totient : ℝ) * (-2 * α ^ 2 * (n.totient : ℝ) - 2 * α + 1) +
        (n.totient : ℝ) ^ 2) := by
  refine (uacg_compl_alphaEnergy_le_part5_sharp hn hodd hα).trans (Real.sqrt_le_sqrt ?_)
  have hN3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hPN : (n.totient : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.totient_lt n (by omega)
  set N : ℝ := (n : ℝ); set P : ℝ := (n.totient : ℝ)
  have h0a := hα.1; have h1a := sub_nonneg.mpr hα.2.le; have hP : 0 ≤ P := Nat.cast_nonneg _
  have h1 : 0 ≤ N ^ 2 - 2 := by { nlinarith }; have h2 : 0 ≤ N ^ 2 - N - P - 1 := by nlinarith
  rw [← sub_nonneg]
  calc 0 ≤ α ^ 2 * (N ^ 2 * (N ^ 2 - 2) + 2 * N * P * (N ^ 2 - N - P - 1) + 2 * P ^ 2) +
        (1 - α) * (N ^ 3 * (2 * P + 2) + P ^ 2) +
        α * (1 - α) * (N ^ 3 * (2 * P + 1) + P ^ 2) := by positivity
    _ = _ := by ring

end Papers.arxiv_2304_02905
