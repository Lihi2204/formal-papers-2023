module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Selvaraj, S. M. Udhaya Sankar, D.
   Dhinakaran, T. P. Anish, "Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy
   Protection", arXiv:2304.10833, https://arxiv.org/abs/2304.10833, DOI:
   https://doi.org/10.14445/23488379/IJEEE-V10I1P105. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10833.SDHE
public import Papers.arxiv_2304_10833.SparseGraph

/-!
# Non-Degenerate Intended-Domain Witnesses

Constructs concrete, non-degenerate intended-domain inhabitants jointly satisfying every
hypothesis of the main theorems in `ASHE`, `SparseGraph`, and `SDHE` at the genuine Paillier
semiprime modulus `N = 35 = 5 * 7` (`gcd(35, φ(35)) = gcd(35, 24) = 1`):

* Valid non-trivial Paillier ciphertexts with non-identity randomness `r ≠ 1` modulo `35`.
* A non-zero `2 × 2` sparse encrypted graph matrix (`S.card = 2 < 4`) together with a non-empty
  disjoint fictitious encrypted-`0` edge set (`F.card = 1`), exercising sparse MVM, fictitious-edge
  invariance, eigenspace invariance, and multi-round outsourced power iteration.
* Concrete Catalano–Fiore degree-2 homomorphic evaluation of the Section 3.2 example
  `(n₀ + n₁)(n₂ + n₃) + (n₄ + n₅)(n₆ + n₇)` and encrypted `2 × 2` matrix-vector multiplication
  with exact `2 ^ 2 = 4` quadratic ciphertext-pair expansion.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2304_10833.paillier_modulus_35_coprime`: `gcd(35, φ(35)) = 1` via
  `Cslib.Crypto.Paillier.coprime_totient`.
* `Papers.arxiv_2304_10833.witness_sparseGraph_fictitiousEdges`: joint non-vacuity witness for
  `IsSparseEncryption`, disjoint non-empty `F`, and encrypted-`0` insertion at modulus `N = 35`.
* `Papers.arxiv_2304_10833.witness_catalanoFiore_sdhe`: joint non-vacuity witness for
  `Degree2SHE`, `dec₂_sdheExampleExpr`, `cfDec₂_cfMulVec`, and `cfMulVec_totalQuadTerms_eq_sq`.
-/

public section

namespace Papers.arxiv_2304_10833

open Cslib Cslib.Crypto Cslib.Crypto.Paillier
open scoped Matrix

/-- The RSA/Paillier semiprime modulus `35 = 5 * 7` satisfies `gcd(35, φ(35)) = 1`. -/
theorem paillier_modulus_35_coprime : Nat.Coprime 35 (Nat.totient 35) := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 7 := by decide
  exact coprime_totient hp hq (by decide) (by decide) (by decide) (by decide)

/-- Non-identity unit `2 ∈ (ZMod 35)ˣ` used as non-trivial Paillier encryption randomness. -/
@[expose] def witnessRand35 : (ZMod 35)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

/-- Helper producing a concrete Paillier ciphertext of `m : ZMod 35` with non-identity randomness
`r = 2 ∈ (ZMod 35)ˣ`. -/
@[expose] def witnessEnc35 (m : ZMod 35) : (ZMod (35 ^ 2))ˣ :=
  oneAddPowHom 35 (.ofAdd m) * powSelfHom 35 witnessRand35

/-- Every `witnessEnc35 m` lies in the support of `paillierEncrypt 35 m`. -/
theorem witnessEnc35_mem_support (m : ZMod 35) :
    witnessEnc35 m ∈ (ProbComp.eval (paillierEncrypt 35 m)).support :=
  mem_support_paillierEncrypt.mpr ⟨witnessRand35, rfl⟩

/-- Non-zero `2 × 2` adjacency matrix `[[0, 3], [2, 0]]` over `ZMod 35`. -/
@[expose] def witnessGraphMatrix : Matrix (Fin 2) (Fin 2) (ZMod 35) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then 2 else 0

/-- Sparse support `S = {(0, 1), (1, 0)}` of `witnessGraphMatrix` (`S.card = 2 < 4`). -/
@[expose] def witnessSparseSupport : Finset (Fin 2 × Fin 2) :=
  {(0, 1), (1, 0)}

/-- Non-empty disjoint fictitious edge set `F = {(0, 0)}` (`Disjoint S F`). -/
@[expose] def witnessFictitiousSet : Finset (Fin 2 × Fin 2) :=
  {(0, 0)}

/-- Joint intended-domain non-vacuity witness for `SparseGraph`: at modulus `N = 35`,
`witnessGraphMatrix` has a valid sparse Paillier encryption on `S` (`S.card = 2 < 4`), a disjoint
non-empty fictitious encrypted-`0` edge set `F` (`F.card = 1`), and exact MVM and 2-round
outsourced power iteration invariance after fictitious edge insertion. -/
theorem witness_sparseGraph_fictitiousEdges :
    let C : Matrix (Fin 2) (Fin 2) (ZMod (35 ^ 2))ˣ :=
      Matrix.of fun i j ↦ witnessEnc35 (witnessGraphMatrix i j)
    let Z : Matrix (Fin 2) (Fin 2) (ZMod (35 ^ 2))ˣ :=
      Matrix.of fun _ _ ↦ witnessEnc35 0
    let v : Fin 2 → ℤ := ![(-2 : ℤ), 5]
    IsSparseEncryption 35 witnessSparseSupport C witnessGraphMatrix ∧
      Disjoint witnessSparseSupport witnessFictitiousSet ∧
      witnessSparseSupport.card < Fintype.card (Fin 2) * Fintype.card (Fin 2) ∧
      (∀ i j, (i, j) ∈ witnessFictitiousSet →
        Z i j ∈ (ProbComp.eval (paillierEncrypt 35 0)).support) ∧
      (fun i ↦ paillierDecrypt 35 (Nat.totient 35)
        (sparsePaillierMulVecLeft (witnessSparseSupport ∪ witnessFictitiousSet)
          (insertFictitiousEdges witnessFictitiousSet C Z) v i)) =
        witnessGraphMatrix *ᵥ (fun j ↦ (v j : ZMod 35)) ∧
      outsourcedPowerIter 35 (witnessSparseSupport ∪ witnessFictitiousSet)
          (insertFictitiousEdges witnessFictitiousSet C Z) 2 (fun j ↦ (v j : ZMod 35)) =
        (witnessGraphMatrix ^ 2) *ᵥ (fun j ↦ (v j : ZMod 35)) := by
  dsimp only
  have hS : IsSparseEncryption 35 witnessSparseSupport
      (Matrix.of fun i j ↦ witnessEnc35 (witnessGraphMatrix i j)) witnessGraphMatrix := by
    rw [isSparseEncryption_iff]
    refine ⟨?_, fun i j _ ↦ witnessEnc35_mem_support _⟩
    intro i j hne
    fin_cases i <;> fin_cases j <;>
      simp_all [witnessGraphMatrix, witnessSparseSupport]
  have hSF : Disjoint witnessSparseSupport witnessFictitiousSet := by decide
  have hZ : ∀ i j, (i, j) ∈ witnessFictitiousSet →
      (Matrix.of fun _ _ ↦ witnessEnc35 0) i j ∈ (ProbComp.eval (paillierEncrypt 35 0)).support :=
    fun _ _ _ ↦ witnessEnc35_mem_support 0
  have hSFvalid := isSparseEncryption_insertFictitiousEdges hS hSF hZ
  refine ⟨hS, hSF, by decide, hZ, ?_, ?_⟩
  · exact paillierDecrypt_sparseMulVecLeft paillier_modulus_35_coprime hSFvalid _
  · exact outsourcedPowerIter_eq_pow_mulVec paillier_modulus_35_coprime hSFvalid 2 _

/-- Concrete Catalano–Fiore level-1 encryption of `m : ZMod 35` with non-zero mask `α = 1`. -/
@[expose] def witnessCFEnc35 (m : ZMod 35) : CatalanoFioreLevel1 35 :=
  ⟨1, witnessEnc35 (m - 1)⟩

/-- Joint intended-domain non-vacuity witness for `SDHE` and Catalano–Fiore over Paillier at
modulus `N = 35`: evaluates both the Section 3.2 expression
`(n₀ + n₁)(n₂ + n₃) + (n₄ + n₅)(n₆ + n₇)` and encrypted-by-encrypted `2 × 2` matrix-vector
multiplication with exact `2 ^ 2 = 4` quadratic ciphertext pairs. -/
theorem witness_catalanoFiore_sdhe :
    let S := catalanoFioreSHE (N := 35) paillier_modulus_35_coprime
    let x : Fin 8 → ZMod 35 := ![1, 2, 3, 4, 5, 6, 2, 3]
    let cx : Fin 8 → CatalanoFioreLevel1 35 := fun i ↦ witnessCFEnc35 (x i)
    let C : Matrix (Fin 2) (Fin 2) (CatalanoFioreLevel1 35) :=
      Matrix.of fun i j ↦ witnessCFEnc35 (witnessGraphMatrix i j)
    let u : Fin 2 → ZMod 35 := ![4, 7]
    let cu : Fin 2 → CatalanoFioreLevel1 35 := fun j ↦ witnessCFEnc35 (u j)
    (∀ i, S.valid₁ (cx i) (x i)) ∧
      S.dec₂ (S.evalDepthOne cx sdheExampleExpr) =
        (x 0 + x 1) * (x 2 + x 3) + (x 4 + x 5) * (x 6 + x 7) ∧
      (fun i ↦ cfDec₂ (cfMulVec C cu i)) = witnessGraphMatrix *ᵥ u ∧
      (∑ i : Fin 2, (cfMulVec C cu i).quadTerms.length) = 4 := by
  dsimp only
  have hcx : ∀ i : Fin 8,
      (catalanoFioreSHE (N := 35) paillier_modulus_35_coprime).valid₁
        (witnessCFEnc35 ((![1, 2, 3, 4, 5, 6, 2, 3] : Fin 8 → ZMod 35) i))
        ((![1, 2, 3, 4, 5, 6, 2, 3] : Fin 8 → ZMod 35) i) :=
    fun i ↦ cfValid₁_iff.mpr (witnessEnc35_mem_support _)
  have hC : ∀ i j : Fin 2, cfValid₁ (witnessCFEnc35 (witnessGraphMatrix i j))
      (witnessGraphMatrix i j) :=
    fun i j ↦ cfValid₁_iff.mpr (witnessEnc35_mem_support _)
  have hcu : ∀ j : Fin 2, cfValid₁ (witnessCFEnc35 ((![4, 7] : Fin 2 → ZMod 35) j))
      ((![4, 7] : Fin 2 → ZMod 35) j) :=
    fun j ↦ cfValid₁_iff.mpr (witnessEnc35_mem_support _)
  refine ⟨hcx, Degree2SHE.dec₂_sdheExampleExpr _ hcx,
    cfDec₂_cfMulVec paillier_modulus_35_coprime hC hcu, ?_⟩
  exact (cfMulVec_totalQuadTerms_eq_sq
    (Matrix.of fun i j ↦ witnessCFEnc35 (witnessGraphMatrix i j))
    (fun j ↦ witnessCFEnc35 ((![4, 7] : Fin 2 → ZMod 35) j))).trans rfl

end Papers.arxiv_2304_10833
