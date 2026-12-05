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

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.CombChoi
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2301_08241.GenericWielandt
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Cayley
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Primitivity Index of Quantum Channels and Zariski Density of Kraus Operators

This module formalizes Section 5.3 ("Primitivity Index of Quantum Channels") and Appendix A
("About the Primitivity Index of a Generic Quantum Channel", by Guillaume Aubrun and Jing Bai)
of Jia and Capel (`arXiv:2301.08241v1`):

1. **Kraus tuples, quantum channels, and primitivity**:
   - The Kraus manifold `krausSet n g` of `g`-tuples `A` in `M_n(ℂ)^g` satisfying
     `∑ r, (A r)ᴴ * A r = 1` (`W_{n,g}`) and its induced `QuantumInformation.QuantumChannel`
     (`krausChannel`).
   - The Choi matrix `channelChoiMatrix Φ`, Kraus rank `krausRank Φ`, eventual full Kraus rank
     (`HasEventuallyFullKrausRank Φ`, `eventuallyFullKrausRankIndex Φ`), primitivity
     (`IsPrimitiveChannel`), primitivity index `primitivityIndex`, equivalence with
     `IsWieGeneratingSystem` and `wieLength`, and the bound
     `primitivityIndex ≤ eventuallyFullKrausRankIndex`.
2. **Appendix A (Aubrun–Bai) — Zariski density of `W_{n,g}` in `M_n(ℂ)^g`**:
   - Lemma 1 (`zariskiClosure_torus_eq_univ`): `𝕋^n` is Zariski-dense in `ℂ^n`.
   - Lemma 2 (`zariskiClosure_unitaryGroup_eq_univ`): `U(n)` is Zariski-dense in `M_n(ℂ)` via
     singular value decomposition (`Matrix.exists_unitary_mul_diagonal_mul_unitary`).
   - Proposition 1 (`zariskiClosure_krausSet_eq_univ`): `W_{n,g}` is Zariski-dense in `M_n(ℂ)^g`
     by induction on `g ≥ 1` via positive-definite matrix square roots (`CFC.sqrt`).

See `Papers.arxiv_2301_08241.ArvesonChannel` for the Arveson Haar–Stinespring measure,
zero-locus nullity theorem, Corollary 4, Conjecture 5, and the zero-error capacity dichotomy.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open scoped ComplexOrder Matrix MatrixOrder Topology
open MeasureTheory QuantumInformation Filter

section QuantumChannelDefs

/-- The set `W_{n,g}` of `g`-tuples of `n × n` complex Kraus operators satisfying the
trace-preserving normalization condition `∑ r, (A r)ᴴ * A r = 1`. -/
def krausSet (n g : ℕ) : Set (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∑ r : Fin g, (A r)ᴴ * A r = 1}

@[simp]
theorem mem_krausSet_iff {n g : ℕ} {A : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    A ∈ krausSet n g ↔ ∑ r : Fin g, (A r)ᴴ * A r = 1 := Iff.rfl

lemma krausChannel_tp {n g : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g) :
    ∑ r : Fin g, star (CStarMatrix.ofMatrix (A r)) * CStarMatrix.ofMatrix (A r) = 1 := by
  ext i j
  have hsum : (∑ r : Fin g, (A r)ᴴ * A r) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    congr_fun (congr_fun hA i) j
  simpa [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    CStarMatrix.star_apply, CStarMatrix.one_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] using hsum

/-- The Schrödinger-picture quantum channel `X ↦ ∑ r, A r * X * (A r)ᴴ` associated to a Kraus
tuple `A ∈ krausSet n g`, packaged as a canonical `QuantumInformation.QuantumChannel`. -/
def krausChannel {n g : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g) :
    QuantumChannel (Fin n) (Fin n) :=
  QuantumChannel.ofSchrodingerKraus (fun r ↦ CStarMatrix.ofMatrix (A r)) (krausChannel_tp A hA)

/-- Action of `krausChannel A hA` on an input matrix `X`. -/
theorem krausChannel_apply {n g : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hA : A ∈ krausSet n g) (X : Matrix (Fin n) (Fin n) ℂ) :
    krausChannel A hA (CStarMatrix.ofMatrix X) =
      CStarMatrix.ofMatrix (∑ r : Fin g, A r * X * (A r)ᴴ) := by
  dsimp only [krausChannel]
  ext i j
  simp [QuantumChannel.ofSchrodingerKraus_apply, CStarMatrix.sum_apply,
    CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]

/-- The `m`-fold iteration `(krausChannel A hA)^[m]` expands over all length-`m` Kraus words. -/
theorem krausChannel_iterate_apply {n g : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hA : A ∈ krausSet n g) (m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ((krausChannel A hA)^[m]) (CStarMatrix.ofMatrix X) =
      CStarMatrix.ofMatrix
        (∑ w : Fin m → Fin g, wordProd A w * X * (wordProd A w)ᴴ) := by
  induction m generalizing X with
  | zero =>
    simp [wordProd_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply, krausChannel_apply, ih]
    refine congrArg CStarMatrix.ofMatrix ?_
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin g)), Fintype.sum_prod_type]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr (α := Fin g) (M := Matrix (Fin n) (Fin n) ℂ) _ _ fun r ↦ ?_
    refine Fintype.sum_congr (α := Fin m → Fin g) (M := Matrix (Fin n) (Fin n) ℂ) _ _ fun w ↦ ?_
    have hsnoc : wordProd A (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin g) (r, w)) =
        wordProd A w * A r := by
      simp only [Fin.snocEquiv_apply, wordProd_snoc]
    rw [hsnoc, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- A quantum channel `Φ` on `M_n(ℂ)` is *primitive* if there exists `l ≥ 1` such that `Φ^l(ρ)`
is strictly positive definite for every nonzero positive semidefinite matrix `ρ`. -/
def IsPrimitiveChannel {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) : Prop :=
  ∃ l : ℕ, 1 ≤ l ∧ ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ ≠ 0 →
    (CStarMatrix.ofMatrix.symm ((Φ^[l]) (CStarMatrix.ofMatrix ρ))).PosDef

/-- The *index of primitivity* `q(Φ)` of a quantum channel `Φ`, defined as the smallest `l ≥ 1`
such that `Φ^l(ρ) > 0` for every nonzero `ρ ≥ 0` (and `0` if `Φ` is not primitive). -/
def primitivityIndex {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) : ℕ :=
  sInf {l : ℕ | 1 ≤ l ∧ ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ ≠ 0 →
    (CStarMatrix.ofMatrix.symm ((Φ^[l]) (CStarMatrix.ofMatrix ρ))).PosDef}

/-- The `m`-fold composition `Φ^m` of a quantum channel `Φ : QuantumChannel (Fin n) (Fin n)` as a
quantum channel. -/
def channelPow {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) : ℕ → QuantumChannel (Fin n) (Fin n)
  | 0 => QuantumChannel.id (Fin n)
  | m + 1 => Φ.comp (channelPow Φ m)

@[simp]
theorem channelPow_zero {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) :
    channelPow Φ 0 = QuantumChannel.id (Fin n) := rfl

@[simp]
theorem channelPow_succ {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) (m : ℕ) :
    channelPow Φ (m + 1) = Φ.comp (channelPow Φ m) := rfl

@[simp]
theorem channelPow_apply {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) (m : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) ℂ) :
    channelPow Φ m X = (Φ^[m]) X := by
  induction m with
  | zero => simp
  | succ m ih => simp [Function.iterate_succ_apply', ih]

/-- The Choi matrix `ω(Φ) = (id ⊗ Φ)(Ω)` of a quantum channel `Φ` on `M_n(ℂ)` as an
`(n × n) × (n × n)` complex matrix. -/
def channelChoiMatrix {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  CStarMatrix.ofMatrix.symm (QuantumInformation.choiMatrixFlat Φ)

/-- The *Kraus rank* of a quantum channel `Φ`, defined as the rank of its Choi matrix
`channelChoiMatrix Φ`. -/
def krausRank {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) : ℕ :=
  (channelChoiMatrix Φ).rank

/-- A quantum channel `Φ` on `M_n(ℂ)` has *eventually full Kraus rank* if there exists `m : ℕ`
such that `Φ^m` has full Kraus rank `n ^ 2`. -/
def HasEventuallyFullKrausRank {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) : Prop :=
  ∃ m : ℕ, krausRank (channelPow Φ m) = n ^ 2

/-- The index `i(Φ)` of eventually having full Kraus rank, defined as the minimal `m : ℕ` for
which `krausRank (Φ^m) = n ^ 2` (and `0` otherwise). -/
def eventuallyFullKrausRankIndex {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) : ℕ :=
  sInf {m : ℕ | krausRank (channelPow Φ m) = n ^ 2}

private lemma matrix_mul_single_mul_conjTranspose_apply {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (i₁ i₂ j₁ j₂ : Fin n) :
    (M * Matrix.single i₁ i₂ (1 : ℂ) * Mᴴ) j₁ j₂ = M j₁ i₁ * star (M j₂ i₂) := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single i₁]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha], zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Choi matrix of `channelPow (krausChannel A hA) m` equals the Gram/outer-product sum
`K * Kᴴ` of the vectorized length-`m` Kraus products `K p w = (wordProd A w) p.2 p.1`. -/
private lemma channelChoiMatrix_channelPow_krausChannel_eq_mul_conjTranspose {n g : ℕ}
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g) (m : ℕ) :
    channelChoiMatrix (channelPow (krausChannel A hA) m) =
      let K : Matrix (Fin n × Fin n) (Fin m → Fin g) ℂ :=
        Matrix.of fun p w ↦ (wordProd A w) p.2 p.1
      K * Kᴴ := by
  ext p q
  dsimp only [channelChoiMatrix]
  change QuantumInformation.choiMatrixFlat (channelPow (krausChannel A hA) m) p q = _
  rw [QuantumInformation.choiMatrixFlat_apply, channelPow_apply, CStarMatrix.stdBasis_def,
    krausChannel_iterate_apply]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.sum_apply,
    matrix_mul_single_mul_conjTranspose_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]

/-- For any Kraus tuple `A ∈ krausSet n g` and iteration count `m : ℕ`, the Kraus rank of
`channelPow (krausChannel A hA) m` equals the `ℂ`-dimension of `wordSpan A m`. -/
theorem krausRank_channelPow_krausChannel {n g : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hA : A ∈ krausSet n g) (m : ℕ) :
    krausRank (channelPow (krausChannel A hA) m) = Module.finrank ℂ (wordSpan A m) := by
  let K : Matrix (Fin n × Fin n) (Fin m → Fin g) ℂ :=
    Matrix.of fun p w ↦ (wordProd A w) p.2 p.1
  have hchoi : channelChoiMatrix (channelPow (krausChannel A hA) m) = K * Kᴴ :=
    channelChoiMatrix_channelPow_krausChannel_eq_mul_conjTranspose A hA m
  rw [krausRank, hchoi, Matrix.rank_self_mul_conjTranspose, Matrix.rank]
  let φ : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] ((Fin n × Fin n) → ℂ) :=
    { toFun := fun M p ↦ M p.2 p.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ Matrix.of fun i j ↦ f (j, i)
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext ⟨_, _⟩; rfl }
  have hrange : LinearMap.range K.mulVecLin = Submodule.map φ.toLinearMap (wordSpan A m) := by
    rw [wordSpan_def, Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hmulVec : K.mulVec c = ∑ w : Fin m → Fin g, c w • (φ ∘ wordProd A (k := m)) w := by
        ext p
        simp only [K, φ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Function.comp_apply, LinearEquiv.coe_mk]
        exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ (c w)
      rw [Matrix.mulVecLin_apply, hmulVec]
      exact Submodule.sum_mem _ fun w _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      refine ⟨Pi.single w 1, ?_⟩
      ext p
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        op_smul_eq_smul, one_smul]
      rfl
  rw [hrange]
  exact (Submodule.equivMapOfInjective φ.toLinearMap φ.injective (wordSpan A m)).finrank_eq.symm

theorem krausRank_krausChannel {n g : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hA : A ∈ krausSet n g) :
    krausRank (krausChannel A hA) = Module.finrank ℂ (wordSpan A 1) := by
  have h1 : channelPow (krausChannel A hA) 1 = krausChannel A hA := by
    ext X; simp
  rw [← h1]
  exact krausRank_channelPow_krausChannel A hA 1

theorem krausRank_channelPow_eq_sq_iff_wordSpan_eq_top {n g : ℕ}
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g) (m : ℕ) :
    krausRank (channelPow (krausChannel A hA) m) = n ^ 2 ↔ wordSpan A m = ⊤ := by
  rw [krausRank_channelPow_krausChannel]
  have htop : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans htop.symm),
    fun h ↦ by rw [h, finrank_top, htop]⟩

/-- For any Kraus tuple `A ∈ krausSet n g`, `krausChannel A hA` has eventually full Kraus rank if
and only if `A` is a Wie-generating system. -/
theorem hasEventuallyFullKrausRank_krausChannel_iff_isWieGeneratingSystem {n g : ℕ}
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g) :
    HasEventuallyFullKrausRank (krausChannel A hA) ↔ IsWieGeneratingSystem A := by
  simp only [HasEventuallyFullKrausRank, isWieGeneratingSystem_def,
    krausRank_channelPow_eq_sq_iff_wordSpan_eq_top A hA]

/-- For any Kraus tuple `A ∈ krausSet n g`, the eventual full Kraus rank index of
`krausChannel A hA` equals `wieLength A`. -/
theorem eventuallyFullKrausRankIndex_krausChannel_eq_wieLength {n g : ℕ}
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g) :
    eventuallyFullKrausRankIndex (krausChannel A hA) = wieLength A := by
  have hset : {m : ℕ | krausRank (channelPow (krausChannel A hA) m) = n ^ 2} =
      {m : ℕ | wordSpan A m = ⊤} := by
    ext m; exact krausRank_channelPow_eq_sq_iff_wordSpan_eq_top A hA m
  rw [eventuallyFullKrausRankIndex, hset]
  by_cases hgen : IsWieGeneratingSystem A
  · have hne : {m : ℕ | wordSpan A m = ⊤}.Nonempty := hgen
    rw [Nat.sInf_def hne, wieLength_def]
    classical simp [hgen]
  · have hemp : {m : ℕ | wordSpan A m = ⊤} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hm; exact hgen ⟨m, hm⟩
    rw [hemp, Nat.sInf_empty, wieLength_def]
    classical simp [hgen]

private lemma exists_wordProd_conjTranspose_mulVec_ne_zero {g n L : ℕ}
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hspan : wordSpan A L = ⊤)
    {v u : Fin n → ℂ} (hv : v ≠ 0) (hu : u ≠ 0) :
    ∃ w : Fin L → Fin g, star (wordProd A w *ᵥ u) ⬝ᵥ v ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.single i₀ j₀ 1
  have hE : E ∈ wordSpan A L := hspan ▸ Submodule.mem_top
  rw [wordSpan_def, Submodule.mem_span_set] at hE
  rcases hE with ⟨c, hc_supp, hc_sum⟩
  have hdot0 : star (E *ᵥ u) ⬝ᵥ v = 0 := by
    rw [← hc_sum, Finsupp.sum]
    have hlin : star ((∑ M ∈ c.support, c M • M) *ᵥ u) ⬝ᵥ v =
        ∑ M ∈ c.support, star (c M) * (star (M *ᵥ u) ⬝ᵥ v) := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, star_sum, star_smul]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun M _ ↦ smul_dotProduct _ _ _
    rw [hlin]
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    rcases hc_supp hM with ⟨w, rfl⟩
    simp [hall w]
  have hdot_ne : star (E *ᵥ u) ⬝ᵥ v ≠ 0 := by
    have hEu : E *ᵥ u = fun j ↦ if i₀ = j then u j₀ else 0 := by
      ext j
      by_cases hj : i₀ = j
      · subst hj; simp [E, Matrix.mulVec, dotProduct, Matrix.single]
      · simp [E, Matrix.mulVec, dotProduct, Matrix.single, hj]
    rw [hEu, dotProduct, Finset.sum_eq_single i₀]
    · simp only [Pi.star_apply, ↓reduceIte, ne_eq, mul_eq_zero, star_eq_zero, not_or]
      exact ⟨hj₀, hi₀⟩
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hdot_ne hdot0

/-- If `wordSpan A L = ⊤` with `1 ≤ L`, then `krausChannel A hA` is primitive with
`primitivityIndex (krausChannel A hA) ≤ L` (Sanz et al. 2010). -/
theorem isPrimitiveChannel_and_primitivityIndex_le_of_wordSpan_eq_top {n g L : ℕ} (hL : 1 ≤ L)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ krausSet n g) (hspan : wordSpan A L = ⊤) :
    IsPrimitiveChannel (krausChannel A hA) ∧ primitivityIndex (krausChannel A hA) ≤ L := by
  have hprim_at_L : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ ≠ 0 →
      (CStarMatrix.ofMatrix.symm
        (((krausChannel A hA)^[L]) (CStarMatrix.ofMatrix ρ))).PosDef := by
    intro ρ hρ hρ0
    rw [krausChannel_iterate_apply]
    simp only [Equiv.symm_apply_apply]
    have hherm : (∑ w : Fin L → Fin g, wordProd A w * ρ * (wordProd A w)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.1.eq, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ ((∑ w : Fin L → Fin g, wordProd A w * ρ * (wordProd A w)ᴴ) *ᵥ v) =
        ∑ w : Fin L → Fin g, star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v)) := by
      simp_rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
    rw [hquad]
    have hnonneg : ∀ w ∈ (Finset.univ : Finset (Fin L → Fin g)),
        0 ≤ (star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).re :=
      fun w _ ↦ (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1
    have him0 : ∀ w ∈ (Finset.univ : Finset (Fin L → Fin g)),
        (star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).im = 0 :=
      fun w _ ↦ ((Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).2).symm
    have hre_sum : (∑ w : Fin L → Fin g,
        star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).re =
        ∑ w : Fin L → Fin g,
          (star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).re := by
      simp
    have him_sum : (∑ w : Fin L → Fin g,
        star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).im = 0 := by
      change Complex.imAddGroupHom _ = 0
      rw [map_sum]
      exact Finset.sum_eq_zero him0
    rw [Complex.lt_def, him_sum, Complex.zero_im, Complex.zero_re, hre_sum]
    refine ⟨?_, rfl⟩
    by_contra hle
    push Not at hle
    have hall0 : ∀ w : Fin L → Fin g,
        (star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).re = 0 :=
      fun w ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
        (le_antisymm hle (Finset.sum_nonneg hnonneg)) w (Finset.mem_univ w)
    let R : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ρ
    have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1
    have hRmat : Rᴴ * R = ρ := by
      rw [hR_herm.eq]
      exact CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
    have hR0 : R ≠ 0 := by
      intro h0; apply hρ0; rw [← hRmat, h0, Matrix.mul_zero]
    obtain ⟨i₁, hrow⟩ := Function.ne_iff.mp hR0
    obtain ⟨j₁, hij₁⟩ := Function.ne_iff.mp hrow
    let u : Fin n → ℂ := fun j ↦ star (R i₁ j)
    have hu : u ≠ 0 := fun h ↦ hij₁ (star_eq_zero.mp (congr_fun h j₁))
    obtain ⟨w, hw⟩ := exists_wordProd_conjTranspose_mulVec_ne_zero hspan hv hu
    have hterm0 := hall0 w
    have hfac : (star ((wordProd A w)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((wordProd A w)ᴴ *ᵥ v))).re =
        ∑ i : Fin n, ‖(R *ᵥ ((wordProd A w)ᴴ *ᵥ v)) i‖ ^ 2 := by
      rw [← hRmat, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
      have hstar_vec : star v ᵥ* wordProd A w ᵥ* Rᴴ =
          star ((R * (wordProd A w)ᴴ) *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.vecMul_vecMul]
      rw [hstar_vec]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm]
      rw [Complex.re_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_mulVec, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hterm0] at hfac
    have hi1_zero : (R *ᵥ ((wordProd A w)ᴴ *ᵥ v)) i₁ = 0 := by
      have hsq : ‖(R *ᵥ ((wordProd A w)ᴴ *ᵥ v)) i₁‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hfac.symm i₁
          (Finset.mem_univ i₁)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    apply hw
    have heq_dot : star (wordProd A w *ᵥ u) ⬝ᵥ v =
        (R *ᵥ ((wordProd A w)ᴴ *ᵥ v)) i₁ := by
      change ∑ k : Fin n, star (∑ l : Fin n, wordProd A w k l * u l) * v k =
        ∑ l : Fin n, R i₁ l * ∑ k : Fin n, (wordProd A w)ᴴ l k * v k
      simp only [u, Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rwa [heq_dot]
  exact ⟨⟨L, hL, hprim_at_L⟩, Nat.sInf_le ⟨hL, hprim_at_L⟩⟩

/-- For any Kraus tuple `A ∈ krausSet n g` with `1 ≤ n` and `IsWieGeneratingSystem A`, the
associated quantum channel is primitive with `primitivityIndex ≤ max 1 (wieLength A)`. -/
theorem primitivityIndex_le_max_one_wieLength {n g : ℕ} (hn : 1 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ krausSet n g)
    (hgen : IsWieGeneratingSystem A) :
    IsPrimitiveChannel (krausChannel A hA) ∧
      primitivityIndex (krausChannel A hA) ≤ max 1 (wieLength A) := by
  have hspan : wordSpan A (wieLength A) = ⊤ := wordSpan_wieLength_eq_top hgen
  rcases Nat.eq_zero_or_pos (wieLength A) with hw0 | hw_pos
  · rw [hw0] at hspan
    have hfin_le : n ^ 2 ≤ 1 := by
      have h1 := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦ Module.finrank ℂ S)
        hspan
      rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
        mul_one, ← sq] at h1
      have h0 : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
        rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
      omega
    have hn1 : n = 1 := by nlinarith
    subst hn1
    have hex_r0 : ∃ r₀ : Fin g, A r₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ r : Fin g, (A r)ᴴ * A r) = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [hall r]
      rw [hA] at h0
      exact zero_ne_one (congr_fun (congr_fun h0 0) 0).symm
    rcases hex_r0 with ⟨r₀, hr₀⟩
    have hmem1 : A r₀ ∈ wordSpan A 1 := by
      simpa [wordProd_succ, wordProd_zero] using wordProd_mem_wordSpan A (fun _ : Fin 1 ↦ r₀)
    have hL1 : wordSpan A 1 = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
      have hpos : 0 < Module.finrank ℂ (wordSpan A 1) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨A r₀, hmem1⟩, 0, Subtype.coe_ne_coe.mp hr₀⟩⟩
      omega
    have hres := isPrimitiveChannel_and_primitivityIndex_le_of_wordSpan_eq_top le_rfl hA hL1
    exact ⟨hres.1, hres.2.trans (le_max_left 1 _)⟩
  · have hres := isPrimitiveChannel_and_primitivityIndex_le_of_wordSpan_eq_top hw_pos hA hspan
    exact ⟨hres.1, hres.2.trans (le_max_right 1 _)⟩

/-- For any Kraus tuple `A ∈ krausSet n g` with `2 ≤ n` and `IsWieGeneratingSystem A`, the
associated quantum channel is primitive with `primitivityIndex ≤ wieLength A`. -/
theorem primitivityIndex_le_wieLength {n g : ℕ} (hn : 2 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ krausSet n g)
    (hgen : IsWieGeneratingSystem A) :
    IsPrimitiveChannel (krausChannel A hA) ∧
      primitivityIndex (krausChannel A hA) ≤ wieLength A := by
  have hw_pos : 1 ≤ wieLength A := by
    by_contra hlt
    have hw0 : wieLength A = 0 := by omega
    have hspan : wordSpan A 0 = ⊤ := hw0 ▸ wordSpan_wieLength_eq_top hgen
    have h1 := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦ Module.finrank ℂ S)
      hspan
    rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, ← sq] at h1
    have h0 : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
      rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
    nlinarith
  have hres := primitivityIndex_le_max_one_wieLength (by omega) hA hgen
  simpa [Nat.max_eq_right hw_pos] using hres

/-- For any Kraus tuple `A ∈ krausSet n g` with `2 ≤ n`, if `krausChannel A hA` has eventually
full Kraus rank, then it is primitive with
`primitivityIndex (krausChannel A hA) ≤ eventuallyFullKrausRankIndex (krausChannel A hA)`
(Sanz et al. 2010). -/
theorem primitivityIndex_le_eventuallyFullKrausRankIndex {n g : ℕ} (hn : 2 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ krausSet n g)
    (hfull : HasEventuallyFullKrausRank (krausChannel A hA)) :
    IsPrimitiveChannel (krausChannel A hA) ∧
      primitivityIndex (krausChannel A hA) ≤ eventuallyFullKrausRankIndex (krausChannel A hA) := by
  have hgen : IsWieGeneratingSystem A :=
    (hasEventuallyFullKrausRank_krausChannel_iff_isWieGeneratingSystem A hA).mp hfull
  rw [eventuallyFullKrausRankIndex_krausChannel_eq_wieLength A hA]
  exact primitivityIndex_le_wieLength hn hA hgen

end QuantumChannelDefs

section ZariskiDensityAubrunBai

/-- The unit circle `𝕋 = {z ∈ ℂ | ‖z‖ = 1}`. -/
def unitCircleSet : Set ℂ := {z : ℂ | ‖z‖ = 1}

theorem infinite_unitCircleSet : unitCircleSet.Infinite := by
  have hinj : Set.InjOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) (Set.Ioo 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨k, hk⟩
    have hmulI : ((t₁ : ℂ) - t₂) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((t₁ : ℂ) - t₂) * Complex.I = (t₁ : ℂ) * Complex.I - (t₂ : ℂ) * Complex.I :=
            sub_mul _ _ _
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := sub_eq_of_eq_add (hk.trans (add_comm _ _))
    have hre : (t₁ : ℂ) - t₂ = 2 * Real.pi * k := by
      have h2 : ((t₁ : ℂ) - t₂) * Complex.I = (2 * Real.pi * k) * Complex.I := by
        rw [hmulI]; ring
      exact mul_right_cancel₀ Complex.I_ne_zero h2
    have hreal : t₁ - t₂ = 2 * Real.pi * k := by exact_mod_cast congrArg Complex.re hre
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [ht₁.1, ht₂.2]
      · rfl
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [ht₁.2, ht₂.1]
    subst hk0; simp at hreal; linarith
  refine (Set.Ioo_infinite (zero_lt_one' ℝ)).image hinj |>.mono ?_
  rintro _ ⟨t, -, rfl⟩
  simp [unitCircleSet, Complex.norm_exp_ofReal_mul_I]

/-- The `n`-torus `𝕋^n` is Zariski-dense in `ℂ^n` for every `n : ℕ`. -/
theorem zariskiClosure_torus_eq_univ (n : ℕ) :
    MvPolynomial.zariskiClosure ℂ (Set.univ.pi fun _ : Fin n ↦ unitCircleSet) = Set.univ :=
  MvPolynomial.zariskiClosure_pi_eq_univ fun _ ↦ infinite_unitCircleSet

/-- Coordinate linear equivalence identifying `Matrix (Fin n) (Fin n) ℂ` with
`(Fin n × Fin n) → ℂ`. -/
def matrixCoordEquiv (n : ℕ) : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] ((Fin n × Fin n) → ℂ) where
  toFun A ij := A ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := by ext; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl

/-- The unitary group `U(n)` is Zariski-dense in `M_n(ℂ)` for every `n : ℕ`. -/
theorem zariskiClosure_unitaryGroup_eq_univ (n : ℕ) :
    MvPolynomial.zariskiClosure ℂ
      (matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) =
        Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let T : Matrix (Fin n) (Fin n) ℂ := (matrixCoordEquiv n).symm x
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary T
  let σ : Fin n → ℂ := fun i ↦ ((Matrix.toEuclideanLin T).singularValues i : ℂ)
  let diagEmb : Fin n → Fin n × Fin n := fun i ↦ (i, i)
  have hdiagEmb_inj : Function.Injective diagEmb := fun i j h ↦ (Prod.mk.inj h).1
  have hdiag_torus : Function.ExtendByZero.linearMap ℂ ℂ diagEmb ''
      (Set.univ.pi fun _ : Fin n ↦ unitCircleSet) ⊆
      matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    rintro _ ⟨d, hd, rfl⟩
    refine ⟨Matrix.diagonal d, ?_, ?_⟩
    · change Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hd_i : ‖d i‖ = 1 := hd i (Set.mem_univ i)
        have hmul : d i * star (d i) = 1 := by
          rw [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_one]
          congr 1; rw [Complex.normSq_eq_norm_sq, hd_i, one_pow]
        have hmul' : d i * (starRingEnd ℂ) (d i) = 1 := by simpa [RCLike.star_def] using hmul
        simp [Matrix.mul_apply, Matrix.diagonal, hmul']
      · simp [Matrix.mul_apply, Matrix.diagonal, hij, Ne.symm hij]
    · ext ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        change (Matrix.diagonal d) i i = Function.extend diagEmb d 0 (i, i)
        rw [hdiagEmb_inj.extend_apply, Matrix.diagonal_apply_eq]
      · have hnot : (i, j) ∉ Set.range diagEmb := by
          rintro ⟨k, hk⟩; exact hij ((Prod.mk.inj hk).1.symm.trans (Prod.mk.inj hk).2)
        change (Matrix.diagonal d) i j = Function.extend diagEmb d 0 (i, j)
        rw [Function.extend_apply' _ _ _ hnot, Matrix.diagonal_apply_ne _ hij]
        rfl
  have hdiag_mem : matrixCoordEquiv n (Matrix.diagonal σ) ∈
      MvPolynomial.zariskiClosure ℂ
        (matrixCoordEquiv n ''
          (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) := by
    have hσ_ext : matrixCoordEquiv n (Matrix.diagonal σ) =
        Function.ExtendByZero.linearMap ℂ ℂ diagEmb σ := by
      ext ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        change (Matrix.diagonal σ) i i = Function.extend diagEmb σ 0 (i, i)
        rw [hdiagEmb_inj.extend_apply, Matrix.diagonal_apply_eq]
      · have hnot : (i, j) ∉ Set.range diagEmb := by
          rintro ⟨k, hk⟩; exact hij ((Prod.mk.inj hk).1.symm.trans (Prod.mk.inj hk).2)
        change (Matrix.diagonal σ) i j = Function.extend diagEmb σ 0 (i, j)
        rw [Function.extend_apply' _ _ _ hnot, Matrix.diagonal_apply_ne _ hij]
        rfl
    rw [hσ_ext]
    have hcl := MvPolynomial.zariskiClosure_image_extendByZero (k := ℂ) hdiagEmb_inj
      (Set.univ.pi fun _ : Fin n ↦ unitCircleSet)
    rw [zariskiClosure_torus_eq_univ n, Set.image_univ] at hcl
    have hmem_range : Function.ExtendByZero.linearMap ℂ ℂ diagEmb σ ∈
        Set.range (Function.ExtendByZero.linearMap ℂ ℂ diagEmb) := ⟨σ, rfl⟩
    rw [← hcl] at hmem_range
    exact (MvPolynomial.zariskiClosure ℂ).monotone hdiag_torus hmem_range
  let L_UV : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ (U : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp
      invFun := fun M ↦
        (star U : Matrix (Fin n) (Fin n) ℂ) * M * (star V : Matrix (Fin n) (Fin n) ℂ)
      left_inv := fun M ↦ by
        have hU : (star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp U.2
        have hV : (V : Matrix (Fin n) (Fin n) ℂ) * (star V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff.mp V.2
        calc (star U : Matrix (Fin n) (Fin n) ℂ) *
              ((U : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)) *
              (star V : Matrix (Fin n) (Fin n) ℂ)
            = ((star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) * M *
                ((V : Matrix (Fin n) (Fin n) ℂ) * (star V : Matrix (Fin n) (Fin n) ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = M := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M ↦ by
        have hU : (U : Matrix (Fin n) (Fin n) ℂ) * (star U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff.mp U.2
        have hV : (star V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp V.2
        calc (U : Matrix (Fin n) (Fin n) ℂ) *
              ((star U : Matrix (Fin n) (Fin n) ℂ) * M * (star V : Matrix (Fin n) (Fin n) ℂ)) *
              (V : Matrix (Fin n) (Fin n) ℂ)
            = ((U : Matrix (Fin n) (Fin n) ℂ) * (star U : Matrix (Fin n) (Fin n) ℂ)) * M *
                ((star V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = M := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one] }
  let e_UV : ((Fin n × Fin n) → ℂ) ≃ₗ[ℂ] ((Fin n × Fin n) → ℂ) :=
    (matrixCoordEquiv n).symm.trans (L_UV.trans (matrixCoordEquiv n))
  have he_img : e_UV ''
      (matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) ⊆
      matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    refine ⟨L_UV W, ?_, by simp [e_UV]⟩
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ U.2 hW) V.2
  have hx_eq : x = e_UV (matrixCoordEquiv n (Matrix.diagonal σ)) := by
    simp only [e_UV, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change x = matrixCoordEquiv n (L_UV (Matrix.diagonal σ))
    have hT : L_UV (Matrix.diagonal σ) = T := hSVD.symm
    rw [hT]; exact ((matrixCoordEquiv n).apply_symm_apply x).symm
  rw [hx_eq]
  have hmem_e := MvPolynomial.zariskiClosure_image_linearEquiv e_UV
    (matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)))
  have hpt : e_UV (matrixCoordEquiv n (Matrix.diagonal σ)) ∈
      e_UV '' MvPolynomial.zariskiClosure ℂ
        (matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) :=
    ⟨matrixCoordEquiv n (Matrix.diagonal σ), hdiag_mem, rfl⟩
  rw [← hmem_e] at hpt
  exact (MvPolynomial.zariskiClosure ℂ).monotone he_img hpt

/-- The Kraus normalization set `W_{n,g} = krausSet n g` is Zariski-dense in `M_n(ℂ)^g` for
every `n : ℕ` and `1 ≤ g`. -/
theorem zariskiClosure_krausSet_eq_univ (n g : ℕ) (hg : 1 ≤ g) :
    MvPolynomial.zariskiClosure ℂ (matrixTupleCoordEquiv g n '' krausSet n g) = Set.univ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  induction m with
  | zero =>
    let eIdx : (Fin 1 × Fin n × Fin n) ≃ (Fin n × Fin n) :=
      { toFun := fun p ↦ p.2
        invFun := fun ij ↦ (0, ij)
        left_inv := fun ⟨r, ij⟩ ↦ by fin_cases r; rfl
        right_inv := fun _ ↦ rfl }
    let eCoord : ((Fin 1 × Fin n × Fin n) → ℂ) ≃ₗ[ℂ] ((Fin n × Fin n) → ℂ) :=
      LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) eIdx
    have himg : eCoord '' (matrixTupleCoordEquiv 1 n '' krausSet n 1) =
        matrixCoordEquiv n '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
      ext y; constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        refine ⟨A 0, ?_, ?_⟩
        · change A 0 ∈ Matrix.unitaryGroup (Fin n) ℂ
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
          simpa [krausSet] using hA
        · ext ⟨i, j⟩; rfl
      · rintro ⟨U, hU, rfl⟩
        refine ⟨matrixTupleCoordEquiv 1 n (fun _ ↦ U), ⟨fun _ ↦ U, ?_, rfl⟩, ?_⟩
        · rw [mem_krausSet_iff, Finset.univ_unique, Finset.sum_singleton]
          exact Matrix.mem_unitaryGroup_iff'.mp hU
        · ext ⟨i, j⟩; rfl
    have hcl := MvPolynomial.zariskiClosure_image_linearEquiv eCoord
      (matrixTupleCoordEquiv 1 n '' krausSet n 1)
    rw [himg, zariskiClosure_unitaryGroup_eq_univ n] at hcl
    ext x
    have hx : eCoord x ∈ eCoord '' MvPolynomial.zariskiClosure ℂ
        (matrixTupleCoordEquiv 1 n '' krausSet n 1) := by
      rw [← hcl]; exact Set.mem_univ _
    rcases hx with ⟨z, hz, hzx⟩
    rw [← eCoord.injective hzx]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hz⟩
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hih := ih hm1
    let c : ℂ := ((1 / 2 : ℝ) : ℂ)
    let s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    have hs_mul : star s * s + star c * c = 1 := by
      simp only [s, c, RCLike.star_def, Complex.conj_ofReal]
      norm_cast
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hs_ne : s ≠ 0 := by
      simp only [s, ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, Real.sqrt_eq_zero',
        OfNat.ofNat_ne_zero, or_false]
      norm_num
    let M₀ : Matrix (Fin n) (Fin n) ℂ := c • (1 : Matrix (Fin n) (Fin n) ℂ)
    let Csqrt : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ)
    let Φ : ((Fin (m + 1) × Fin n × Fin n) → ℂ) ≃ₗ[ℂ]
        ((Fin (m + 1) × Fin n × Fin n) → ℂ) :=
      LinearEquiv.smulOfNeZero ℂ _ s hs_ne
    have hΦ_img : Φ '' (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1)) ⊆
        {y : (Fin (m + 1) × Fin n × Fin n) → ℂ |
          Fin.snoc ((matrixTupleCoordEquiv (m + 1) n).symm y) M₀ ∈ krausSet n (m + 2)} := by
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      rw [Set.mem_ofPred_eq, mem_krausSet_iff, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hterm : ∀ r : Fin (m + 1),
          (((matrixTupleCoordEquiv (m + 1) n).symm
            (Φ (matrixTupleCoordEquiv (m + 1) n A))) r)ᴴ *
            ((matrixTupleCoordEquiv (m + 1) n).symm
              (Φ (matrixTupleCoordEquiv (m + 1) n A))) r =
            (star s * s) • ((A r)ᴴ * A r) := by
        intro r
        have heq : ((matrixTupleCoordEquiv (m + 1) n).symm
            (Φ (matrixTupleCoordEquiv (m + 1) n A))) r = s • A r := by
          ext i j; simp [Φ]
        rw [heq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp_rw [hterm]
      rw [← Finset.smul_sum, hA]
      simp only [M₀, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_one, Matrix.mul_one, ← add_smul]
      rw [mul_comm c (star c), hs_mul, one_smul]
    have hsnoc_mem : ∀ Y : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ,
        matrixTupleCoordEquiv (m + 2) n (Fin.snoc Y M₀) ∈
          MvPolynomial.zariskiClosure ℂ
            (matrixTupleCoordEquiv (m + 2) n '' krausSet n (m + 2)) := by
      intro Y
      let P_snoc : (Fin (m + 2) × Fin n × Fin n) →
          MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ :=
        fun ⟨r, i, j⟩ ↦ Fin.lastCases (MvPolynomial.C (M₀ i j))
          (fun r' ↦ MvPolynomial.X (r', i, j)) r
      have hP_eval : ∀ Z : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ,
          (fun t ↦ MvPolynomial.aeval (matrixTupleCoordEquiv (m + 1) n Z) (P_snoc t)) =
            matrixTupleCoordEquiv (m + 2) n (Fin.snoc Z M₀) := by
        intro Z; ext ⟨r, i, j⟩
        refine Fin.lastCases ?_ ?_ r <;> simp [P_snoc]
      have hcl_Φ := MvPolynomial.zariskiClosure_image_linearEquiv Φ
        (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1))
      rw [hih, Set.image_univ_of_surjective Φ.surjective] at hcl_Φ
      have hY_mem : matrixTupleCoordEquiv (m + 1) n Y ∈
          MvPolynomial.zariskiClosure ℂ
            (Φ '' (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1))) := by
        rw [hcl_Φ]; exact Set.mem_univ _
      have himg_cl := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P_snoc
        (Φ '' (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1)))
        ⟨matrixTupleCoordEquiv (m + 1) n Y, hY_mem, rfl⟩
      have hY_rew : (fun t ↦ MvPolynomial.aeval (matrixTupleCoordEquiv (m + 1) n Y) (P_snoc t)) =
          matrixTupleCoordEquiv (m + 2) n (Fin.snoc Y M₀) := hP_eval Y
      dsimp only at himg_cl
      rw [hY_rew] at himg_cl
      refine (MvPolynomial.zariskiClosure ℂ).monotone ?_ himg_cl
      rintro _ ⟨y, hy, rfl⟩
      have hsnoc_y := hΦ_img hy
      have hrew := hP_eval ((matrixTupleCoordEquiv (m + 1) n).symm y)
      rw [(matrixTupleCoordEquiv (m + 1) n).apply_symm_apply y] at hrew
      dsimp only
      rw [hrew]
      exact ⟨Fin.snoc ((matrixTupleCoordEquiv (m + 1) n).symm y) M₀, hsnoc_y, rfl⟩
    -- Next extend from scalar `M₀` to all `M` with `‖M‖ < 1` via `CFC.sqrt (1 - Mᴴ * M)`,
    -- and conclude by openness of `{A | ‖toEuclideanCLM (A (Fin.last (m + 1)))‖ < 1}` in `ℂ^N`.
    have hball_sub : ∀ A : Fin (m + 2) → Matrix (Fin n) (Fin n) ℂ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A (Fin.last (m + 1)))‖ < 1 →
        matrixTupleCoordEquiv (m + 2) n A ∈
          MvPolynomial.zariskiClosure ℂ
            (matrixTupleCoordEquiv (m + 2) n '' krausSet n (m + 2)) := by
      intro A hA_norm
      let M := A (Fin.last (m + 1))
      let C : Matrix (Fin n) (Fin n) ℂ := 1 - Mᴴ * M
      have hC_pos : C.PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos
          (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self M))
          fun v hv ↦ ?_
        have hv_eucl : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n)) ≠ 0 := by
          intro h0; apply hv
          exact congrArg (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ) h0
        have hnorm_lt : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 v)‖ <
            ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ := by
          calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 v)‖
              ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ *
                  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ < 1 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ :=
                mul_lt_mul_of_pos_right hA_norm (norm_pos_iff.mpr hv_eucl)
            _ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ := one_mul _
        have hsq_lt : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 v)‖ ^ 2 <
            ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 :=
          sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
        have hq : star v ⬝ᵥ (C *ᵥ v) =
            ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 -
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 v)‖ ^ 2 : ℝ) : ℂ) := by
          have hv2 : ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 : ℝ) : ℂ) =
              star v ⬝ᵥ v := by
            simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              dotProduct, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
          have hMv2 : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 v)‖ ^ 2 : ℝ) : ℂ) =
              star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
            simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              dotProduct, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
              Matrix.toEuclideanCLM_apply]
          rw [Complex.ofReal_sub, hv2, hMv2]
          simp [C, Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec,
            Matrix.star_mulVec]
        rw [hq, Complex.lt_def, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
          Complex.zero_im]
        exact ⟨sub_pos.mpr hsq_lt, rfl⟩
      let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt C
      have hS_herm : S.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
      have hS_mul : Sᴴ * S = C := by
        rw [hS_herm.eq]; exact CFC.sqrt_mul_sqrt_self C hC_pos.posSemidef.nonneg
      have hS_unit : IsUnit S :=
        isUnit_of_mul_isUnit_right (hS_mul.symm ▸ hC_pos.isUnit)
      let S_inv : Matrix (Fin n) (Fin n) ℂ := ↑hS_unit.unit⁻¹
      have hS_inv_mul : S_inv * S = 1 := hS_unit.unit.inv_mul
      have hS_mul_inv : S * S_inv = 1 := hS_unit.unit.mul_inv
      let R_S : ((Fin (m + 1) × Fin n × Fin n) → ℂ) ≃ₗ[ℂ]
          ((Fin (m + 1) × Fin n × Fin n) → ℂ) :=
        { toFun := fun y ↦ matrixTupleCoordEquiv (m + 1) n
            (fun r ↦ ((matrixTupleCoordEquiv (m + 1) n).symm y r) * S)
          map_add' := fun y₁ y₂ ↦ by
            have hadd : (matrixTupleCoordEquiv (m + 1) n).symm (y₁ + y₂) =
                (matrixTupleCoordEquiv (m + 1) n).symm y₁ +
                  (matrixTupleCoordEquiv (m + 1) n).symm y₂ := map_add _ y₁ y₂
            simp only [hadd, Pi.add_apply, Matrix.add_mul]
            exact map_add (matrixTupleCoordEquiv (m + 1) n) _ _
          map_smul' := fun a y ↦ by
            have hsmul : (matrixTupleCoordEquiv (m + 1) n).symm (a • y) =
                a • (matrixTupleCoordEquiv (m + 1) n).symm y := map_smul _ a y
            simp only [hsmul, Pi.smul_apply, Matrix.smul_mul]
            exact map_smul (matrixTupleCoordEquiv (m + 1) n) a _
          invFun := fun y ↦ matrixTupleCoordEquiv (m + 1) n
            (fun r ↦ ((matrixTupleCoordEquiv (m + 1) n).symm y r) * S_inv)
          left_inv := fun y ↦ by
            have h1 : (matrixTupleCoordEquiv (m + 1) n).symm
                (matrixTupleCoordEquiv (m + 1) n
                  (fun r ↦ ((matrixTupleCoordEquiv (m + 1) n).symm y r) * S)) =
                fun r ↦ ((matrixTupleCoordEquiv (m + 1) n).symm y r) * S :=
              (matrixTupleCoordEquiv (m + 1) n).symm_apply_apply _
            simp only [h1, Matrix.mul_assoc, hS_mul_inv, Matrix.mul_one]
            exact (matrixTupleCoordEquiv (m + 1) n).apply_symm_apply y
          right_inv := fun y ↦ by
            have h1 : (matrixTupleCoordEquiv (m + 1) n).symm
                (matrixTupleCoordEquiv (m + 1) n
                  (fun r ↦ ((matrixTupleCoordEquiv (m + 1) n).symm y r) * S_inv)) =
                fun r ↦ ((matrixTupleCoordEquiv (m + 1) n).symm y r) * S_inv :=
              (matrixTupleCoordEquiv (m + 1) n).symm_apply_apply _
            simp only [h1, Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]
            exact (matrixTupleCoordEquiv (m + 1) n).apply_symm_apply y }
      have hR_img : R_S '' (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1)) ⊆
          {y : (Fin (m + 1) × Fin n × Fin n) → ℂ |
            Fin.snoc ((matrixTupleCoordEquiv (m + 1) n).symm y) M ∈ krausSet n (m + 2)} := by
        rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
        rw [Set.mem_ofPred_eq, mem_krausSet_iff, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hterm : ∀ r : Fin (m + 1),
            (((matrixTupleCoordEquiv (m + 1) n).symm
              (R_S (matrixTupleCoordEquiv (m + 1) n X))) r)ᴴ *
              ((matrixTupleCoordEquiv (m + 1) n).symm
                (R_S (matrixTupleCoordEquiv (m + 1) n X))) r =
              Sᴴ * ((X r)ᴴ * X r) * S := by
          intro r
          have heq : ((matrixTupleCoordEquiv (m + 1) n).symm
              (R_S (matrixTupleCoordEquiv (m + 1) n X))) r = X r * S := by
            simp [R_S]
          rw [heq, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hX, Matrix.mul_one, hS_mul]
        dsimp only [C]
        exact sub_add_cancel _ _
      let P_snocM : (Fin (m + 2) × Fin n × Fin n) →
          MvPolynomial (Fin (m + 1) × Fin n × Fin n) ℂ :=
        fun ⟨r, i, j⟩ ↦ Fin.lastCases (MvPolynomial.C (M i j))
          (fun r' ↦ MvPolynomial.X (r', i, j)) r
      have hP_evalM : ∀ Z : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ,
          (fun t ↦ MvPolynomial.aeval (matrixTupleCoordEquiv (m + 1) n Z) (P_snocM t)) =
            matrixTupleCoordEquiv (m + 2) n (Fin.snoc Z M) := by
        intro Z; ext ⟨r, i, j⟩
        refine Fin.lastCases ?_ ?_ r <;> simp [P_snocM]
      have hcl_R := MvPolynomial.zariskiClosure_image_linearEquiv R_S
        (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1))
      rw [hih, Set.image_univ_of_surjective R_S.surjective] at hcl_R
      let Y₀ : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ := fun r ↦ A (Fin.castSucc r)
      have hY₀_mem : matrixTupleCoordEquiv (m + 1) n Y₀ ∈
          MvPolynomial.zariskiClosure ℂ
            (R_S '' (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1))) := by
        rw [hcl_R]; exact Set.mem_univ _
      have himg_clM := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P_snocM
        (R_S '' (matrixTupleCoordEquiv (m + 1) n '' krausSet n (m + 1)))
        ⟨matrixTupleCoordEquiv (m + 1) n Y₀, hY₀_mem, rfl⟩
      have hA_snoc : Fin.snoc Y₀ M = A := by
        ext r i j; refine Fin.lastCases ?_ ?_ r <;> simp [Y₀, M]
      have hY₀_rew : (fun t ↦ MvPolynomial.aeval (matrixTupleCoordEquiv (m + 1) n Y₀) (P_snocM t)) =
          matrixTupleCoordEquiv (m + 2) n A := by
        rw [hP_evalM Y₀, hA_snoc]
      dsimp only at himg_clM
      rw [hY₀_rew] at himg_clM
      refine (MvPolynomial.zariskiClosure ℂ).monotone ?_ himg_clM
      rintro _ ⟨y, hy, rfl⟩
      have hsnoc_y := hR_img hy
      have hrew := hP_evalM ((matrixTupleCoordEquiv (m + 1) n).symm y)
      rw [(matrixTupleCoordEquiv (m + 1) n).apply_symm_apply y] at hrew
      dsimp only
      rw [hrew]
      exact ⟨Fin.snoc ((matrixTupleCoordEquiv (m + 1) n).symm y) M, hsnoc_y, rfl⟩
    -- Since `{x | ‖toEuclideanCLM (((matrixTupleCoordEquiv (m + 2) n).symm x) (Fin.last _))‖ < 1}`
    -- is nonempty and open, its Lebesgue measure is positive, so no nonzero polynomial vanishes
    -- on it (`volume_setOf_mvPolynomial_aeval_eq_zero_complex`).
    ext x
    simp only [MvPolynomial.mem_zariskiClosure_iff, Set.mem_univ, iff_true]
    intro P hP
    by_contra hP0
    have hP_ne : P ≠ 0 := fun h ↦ hP0 (by simp [h])
    let L_last : ((Fin (m + 2) × Fin n × Fin n) → ℂ) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      { toFun := fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
          (((matrixTupleCoordEquiv (m + 2) n).symm z) (Fin.last (m + 1)))
        map_add' := fun z₁ z₂ ↦ by ext v; simp
        map_smul' := fun a z ↦ by ext v; simp }
    let U_open : Set ((Fin (m + 2) × Fin n × Fin n) → ℂ) := {z | ‖L_last z‖ < 1}
    have hU_open : IsOpen U_open :=
      isOpen_lt (continuous_norm.comp L_last.toContinuousLinearMap.continuous) continuous_const
    have hU_ne : U_open.Nonempty := ⟨0, by simp [U_open, L_last]⟩
    have hU_sub : U_open ⊆ {z | MvPolynomial.aeval z P = 0} := by
      intro z hz
      have hcl_z := hball_sub ((matrixTupleCoordEquiv (m + 2) n).symm z) hz
      rw [(matrixTupleCoordEquiv (m + 2) n).apply_symm_apply z,
        MvPolynomial.mem_zariskiClosure_iff] at hcl_z
      exact hcl_z P hP
    have hvol_pos : 0 < volume U_open := hU_open.measure_pos volume hU_ne
    have hvol_zero : volume {z : (Fin (m + 2) × Fin n × Fin n) → ℂ | MvPolynomial.aeval z P = 0} =
        0 := volume_setOf_mvPolynomial_aeval_eq_zero_complex hP_ne
    exact (ne_of_gt hvol_pos) (measure_mono_null hU_sub hvol_zero)

end ZariskiDensityAubrunBai

end Papers.arxiv_2301_08241
