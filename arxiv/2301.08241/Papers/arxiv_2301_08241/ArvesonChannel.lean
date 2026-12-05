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

public import Papers.arxiv_2301_08241.QuantumChannel

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Cayley
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Arveson Haar–Stinespring Measure and Generic Quantum Channel Primitivity

This module completes the formalization of Section 5.3 ("Primitivity Index of Quantum Channels")
and Appendix A of Jia and Capel (`arXiv:2301.08241v1`):

- `stinespringKrausProj`, `stinespringKrausProj_mem_krausSet`, `surjOn_stinespringKrausProj`:
  the Stinespring block projection `π_{n,g} : U(gn) → W_{n,g}` and its surjectivity via
  Gram–Schmidt orthonormal extension.
- `arvesonKrausMeasure`, `instIsProbabilityMeasureArvesonKrausMeasure`: the canonical Arveson
  Haar-induced probability measure on `W_{n,g}` (Arveson, *Commun. Math. Phys.* 286, 2009).
- `arvesonKrausMeasure_zeroLocus_eq_zero`: Arveson's zero-locus nullity theorem proved via
  Cayley-transform curves and Fubini's theorem.
- `two_mul_logb_le_wieLength`, `logb_le_primitivityIndex`, `generic_kraus_wieLength_le`,
  `generic_quantum_channel_primitivityIndex` (Corollary 4, `cor:generic_Kraus_quantum_channels`):
  with probability `1` under `arvesonKrausMeasure`, a random Kraus tuple generates `M_n(ℂ)` with
  `2 * Real.logb g n ≤ wieLength A ≤ 2 * Nat.clog g n` and induces a primitive quantum channel
  with `Real.logb g n ≤ primitivityIndex ≤ 2 * Nat.clog g n`, together with the non-degenerate
  witness `exists_primitive_krausChannel_nondegenerate`.
- `QuantumChannelPrimitivityConjecture` (Conjecture 5, `conj:injectivityChannel`).
- `HasZeroErrorBlockCode`, `not_hasZeroErrorBlockCode_of_primitivityIndex_le`: the zero-error
  capacity dichotomy (`C_0^m(Φ) = 0` once `m ≥ q(Φ)`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open scoped ComplexOrder Matrix MatrixOrder Topology
open MeasureTheory QuantumInformation Filter

section ArvesonMeasureAndCorollary4

/-- The Stinespring block projection `π_{n,g} : U(gn) → W_{n,g}`, extracting the first `n`
columns of a unitary matrix `U ∈ U(Fin g × Fin n)` as `g` Kraus blocks of size `n × n`. -/
def stinespringKrausProj (g n : ℕ) (hg : 1 ≤ g)
    (U : Matrix.unitaryGroup (Fin g × Fin n) ℂ) :
    Fin g → Matrix (Fin n) (Fin n) ℂ :=
  fun r ↦ Matrix.of fun i j ↦ (U : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) (r, i) (⟨0, hg⟩, j)

/-- Every image of `stinespringKrausProj g n hg` lies in `krausSet n g`. -/
theorem stinespringKrausProj_mem_krausSet (g n : ℕ) (hg : 1 ≤ g)
    (U : Matrix.unitaryGroup (Fin g × Fin n) ℂ) :
    stinespringKrausProj g n hg U ∈ krausSet n g := by
  rw [mem_krausSet_iff]
  ext i j
  have hunit : (star (U : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) *
      (U : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ)) (⟨0, hg⟩, i) (⟨0, hg⟩, j) =
      (1 : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) (⟨0, hg⟩, i) (⟨0, hg⟩, j) :=
    congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U.2) _) _
  simpa [stinespringKrausProj, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.star_apply, Fintype.sum_prod_type, Matrix.one_apply] using hunit

/-- Every Kraus tuple `A ∈ krausSet n g` arises as `stinespringKrausProj g n hg U` for some
unitary dilation `U ∈ U(Fin g × Fin n)` (Stinespring dilation via Gram–Schmidt extension). -/
theorem surjOn_stinespringKrausProj (g n : ℕ) (hg : 1 ≤ g) :
    Set.SurjOn (stinespringKrausProj g n hg) Set.univ (krausSet n g) := by
  intro A hA
  let col : Fin n → EuclideanSpace ℂ (Fin g × Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun p : Fin g × Fin n ↦ A p.1 p.2 j)
  have hortho : Orthonormal ℂ col := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hunit : (∑ r : Fin g, (A r)ᴴ * A r) j₁ j₂ =
        (1 : Matrix (Fin n) (Fin n) ℂ) j₁ j₂ := congr_fun (congr_fun hA j₁) j₂
    have hinner : inner ℂ (col j₁) (col j₂) = (∑ r : Fin g, (A r)ᴴ * A r) j₁ j₂ := by
      simp [col, PiLp.inner_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, mul_comm]
    rw [hinner, hunit, Matrix.one_apply]
  let v : (Fin g × Fin n) → EuclideanSpace ℂ (Fin g × Fin n) := fun q ↦ col q.2
  let s : Set (Fin g × Fin n) := {q | q.1 = ⟨0, hg⟩}
  have hs : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro q₁ q₂
    have heq_iff : q₁ = q₂ ↔ q₁.1.2 = q₂.1.2 := by
      constructor
      · intro h; exact congrArg (fun x : s ↦ x.1.2) h
      · intro h2; exact Subtype.ext (Prod.ext (q₁.2.trans q₂.2.symm) h2)
    have hinner := orthonormal_iff_ite.mp hortho q₁.1.2 q₂.1.2
    simpa only [Set.domRestrict_apply, v, heq_iff] using hinner
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (v := v) (by simp)
  let Umat : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ :=
    Matrix.of fun p q ↦ (b q).ofLp p
  have hU_unit : Umat ∈ Matrix.unitaryGroup (Fin g × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext q₁ q₂
    have hb_inner := orthonormal_iff_ite.mp b.orthonormal q₁ q₂
    have hinner_eq : inner ℂ (b q₁) (b q₂) = (star Umat * Umat) q₁ q₂ := by
      simp [Umat, PiLp.inner_apply, Matrix.mul_apply, Matrix.star_apply, mul_comm]
    rw [← hinner_eq, hb_inner, Matrix.one_apply]
  refine ⟨⟨Umat, hU_unit⟩, Set.mem_univ _, ?_⟩
  ext r i j
  have hcol := hb (⟨0, hg⟩, j) rfl
  simpa [stinespringKrausProj, Umat, v, col] using
    congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp (r, i)) hcol

/-- The canonical Arveson Haar-induced probability measure on `W_{n,g}`, defined as the
pushforward of the normalized Haar probability measure on `U(Fin g × Fin n)` under
`stinespringKrausProj g n hg` (Arveson, *Commun. Math. Phys.* 286, 2009). -/
def arvesonKrausMeasure (g n : ℕ) (hg : 1 ≤ g) :
    Measure (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  Measure.map (stinespringKrausProj g n hg : Matrix.unitaryGroup (Fin g × Fin n) ℂ → _)
    (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin g × Fin n) ℂ)))

theorem continuous_stinespringKrausProj (g n : ℕ) (hg : 1 ≤ g) :
    Continuous (stinespringKrausProj g n hg) := by
  refine continuous_pi fun r ↦ continuous_matrix fun i j ↦ ?_
  exact ((continuous_apply_apply (r, i) ((⟨0, hg⟩ : Fin g), j) :
    Continuous fun M : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ ↦
      M (r, i) ((⟨0, hg⟩ : Fin g), j))).comp
    continuous_subtype_val

private lemma measurable_matrixTupleCoordEquiv (g n : ℕ) :
    Measurable (matrixTupleCoordEquiv g n) :=
  Measurable.of_eval fun ⟨r, _, _⟩ ↦
    (Matrix.measurable_apply).comp (measurable_pi_apply r)

private lemma measurable_stinespringKrausProj (g n : ℕ) (hg : 1 ≤ g) :
    Measurable (stinespringKrausProj g n hg) := by
  refine Measurable.of_eval fun r ↦ ?_
  rw [Matrix.measurable_iff]
  intro i j
  exact (((continuous_apply_apply (r, i) ((⟨0, hg⟩ : Fin g), j) :
    Continuous fun M : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ ↦
      M (r, i) ((⟨0, hg⟩ : Fin g), j))).comp
    continuous_subtype_val).measurable

instance instIsProbabilityMeasureArvesonKrausMeasure (g n : ℕ) (hg : 1 ≤ g) :
    IsProbabilityMeasure (arvesonKrausMeasure g n hg) := by
  let μ := Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin g × Fin n) ℂ))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hself := Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin g × Fin n) ℂ)))
    simpa [μ, TopologicalSpace.PositiveCompacts.coe_top] using hself
  refine ⟨?_⟩
  rw [arvesonKrausMeasure, Measure.map_apply
    (measurable_stinespringKrausProj g n hg : Measurable
      (stinespringKrausProj g n hg : Matrix.unitaryGroup (Fin g × Fin n) ℂ → _))
    MeasurableSet.univ, Set.preimage_univ]
  exact hμ_prob.measure_univ

/-- Zero-locus nullity theorem for Arveson measure: for any nonzero polynomial `P` on
`M_n(ℂ)^g` and `1 ≤ g`, the zero set of `P` on `W_{n,g}` has measure zero with respect to
`arvesonKrausMeasure g n hg`. -/
theorem arvesonKrausMeasure_zeroLocus_eq_zero {g n : ℕ} (hg : 1 ≤ g)
    (P : MvPolynomial (Fin g × Fin n × Fin n) ℂ) (hP : P ≠ 0) :
    arvesonKrausMeasure g n hg
      {A | MvPolynomial.aeval (matrixTupleCoordEquiv g n A) P = 0} = 0 := by
  let UGrp := Matrix.unitaryGroup (Fin g × Fin n) ℂ
  let μ : Measure UGrp := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts UGrp)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hself := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts UGrp))
    simpa [μ, TopologicalSpace.PositiveCompacts.coe_top] using hself
  let proj : UGrp → Fin g → Matrix (Fin n) (Fin n) ℂ := stinespringKrausProj g n hg
  have hproj_cont : Continuous proj := continuous_stinespringKrausProj g n hg
  have hproj_meas : Measurable proj := measurable_stinespringKrausProj g n hg
  let E : Set UGrp :=
    {U | MvPolynomial.eval (matrixTupleCoordEquiv g n (proj U)) P = 0}
  have hmeas_E : MeasurableSet E := by
    refine (isClosed_eq ?_ continuous_const).measurableSet
    exact (MvPolynomial.continuous_eval (p := P)).comp
      ((matrixTupleCoordEquiv g n).toContinuousLinearEquiv.continuous.comp hproj_cont)
  have htarget_meas :
      MeasurableSet {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        MvPolynomial.eval (matrixTupleCoordEquiv g n A) P = 0} := by
    have hpoly_meas : MeasurableSet {x : (Fin g × Fin n × Fin n) → ℂ | MvPolynomial.eval x P = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval (p := P)) continuous_const).measurableSet
    exact (measurable_matrixTupleCoordEquiv g n) hpoly_meas
  have hset_eq :
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        MvPolynomial.aeval (matrixTupleCoordEquiv g n A) P = 0} =
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        MvPolynomial.eval (matrixTupleCoordEquiv g n A) P = 0} := by
    ext A; rfl
  rw [hset_eq, arvesonKrausMeasure, Measure.map_apply hproj_meas htarget_meas]
  change μ E = 0
  have hex_U0 : ∃ U₀ : UGrp, U₀ ∉ E := by
    by_contra hall_E
    push Not at hall_E
    have hP_kraus : ∀ A ∈ krausSet n g,
        MvPolynomial.aeval (matrixTupleCoordEquiv g n A) P = 0 := by
      intro A hA
      rcases surjOn_stinespringKrausProj g n hg hA with ⟨U₀, _, rfl⟩
      exact hall_E U₀
    have hcl := zariskiClosure_krausSet_eq_univ n g hg
    apply hP
    rw [MvPolynomial.funext_iff]
    intro x
    have hx_cl : x ∈ MvPolynomial.zariskiClosure ℂ (matrixTupleCoordEquiv g n '' krausSet n g) := by
      rw [hcl]; exact Set.mem_univ x
    rw [MvPolynomial.mem_zariskiClosure_iff] at hx_cl
    exact hx_cl P (by rintro _ ⟨A, hA, rfl⟩; exact hP_kraus A hA)
  rcases hex_U0 with ⟨U₀, hU₀⟩
  let e1 : (Fin g × Fin n) ≃ Fin (g * n) := finProdFinEquiv
  let eIdx : ((Fin g × Fin n) × (Fin g × Fin n)) ≃ Fin ((g * n) * (g * n)) :=
    (Equiv.prodCongr e1 e1).trans finProdFinEquiv
  let N := (g * n) * (g * n)
  let H_basis : Fin N → Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ := fun idx ↦
    let ab := eIdx.symm idx
    if ab.1 = ab.2 then Matrix.single ab.1 ab.1 1
    else if e1 ab.1 < e1 ab.2 then Matrix.single ab.1 ab.2 1 + Matrix.single ab.2 ab.1 1
    else Complex.I • (Matrix.single ab.2 ab.1 1 - Matrix.single ab.1 ab.2 1)
  have hH_basis_herm : ∀ idx : Fin N, (H_basis idx).IsHermitian := by
    intro idx
    dsimp only [H_basis]
    split_ifs with h1 h2
    · rw [h1]; ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.single_apply, RCLike.star_def]
      by_cases hp : (eIdx.symm idx).2 = p <;> by_cases hq : (eIdx.symm idx).2 = q <;>
        simp [hp, hq]
    · ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.single_apply, RCLike.star_def,
        and_comm, map_add, apply_ite (starRingEnd ℂ), map_one, map_zero, add_comm]
    · ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.single_apply, RCLike.star_def, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        by_cases h1p : (eIdx.symm idx).1 = p <;> by_cases h2p : (eIdx.symm idx).2 = p
        · exfalso; exact h1 (h1p.trans h2p.symm)
        · simp [h1p, h2p]
        · simp [h1p, h2p]
        · simp [h1p, h2p]
      · by_cases h1p : (eIdx.symm idx).1 = p <;> by_cases h1q : (eIdx.symm idx).1 = q <;>
          by_cases h2p : (eIdx.symm idx).2 = p <;> by_cases h2q : (eIdx.symm idx).2 = q <;>
          simp [hpq, Ne.symm hpq, h1p, h1q, h2p, h2q, Complex.conj_I]
  have hH_span : ∀ H : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ, H.IsHermitian →
      ∃ x : Fin N → ℝ, ∑ idx : Fin N, (x idx : ℂ) • H_basis idx = H := by
    intro H hH
    let coeff : (Fin g × Fin n) × (Fin g × Fin n) → ℝ := fun ab ↦
      if ab.1 = ab.2 then (H ab.1 ab.1).re
      else if e1 ab.1 < e1 ab.2 then (H ab.1 ab.2).re
      else (H ab.2 ab.1).im
    refine ⟨fun idx ↦ coeff (eIdx.symm idx), ?_⟩
    let term : (Fin g × Fin n) × (Fin g × Fin n) → Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ :=
      fun ab ↦
        (coeff ab : ℂ) •
          (if ab.1 = ab.2 then Matrix.single ab.1 ab.1 1
           else if e1 ab.1 < e1 ab.2 then Matrix.single ab.1 ab.2 1 + Matrix.single ab.2 ab.1 1
           else Complex.I • (Matrix.single ab.2 ab.1 1 - Matrix.single ab.1 ab.2 1))
    change (∑ idx : Fin N, term (eIdx.symm idx)) = H
    rw [Equiv.sum_comp eIdx.symm term]
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, term, coeff]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single (p, p)]
      · have hre : ((H p p).re : ℂ) = H p p := by
          have him : (H p p).im = 0 := by
            have hconj := congr_fun (congr_fun hH.eq p) p
            simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im,
              Complex.ext_iff] at hconj
            linarith
          apply Complex.ext <;> simp [him]
        simp [Matrix.single, hre]
      · intro ab _ hab
        split_ifs with h1 h2
        · have hap : ab.1 ≠ p := fun h ↦ hab (Prod.ext h (h1.symm.trans h))
          simp [Matrix.single, hap]
        · have hne1 : ¬ (ab.1 = p ∧ ab.2 = p) := fun h ↦
            absurd (congrArg e1 (h.1.trans h.2.symm)) (ne_of_lt h2)
          have hne2 : ¬ (ab.2 = p ∧ ab.1 = p) := fun h ↦
            absurd (congrArg e1 (h.2.trans h.1.symm)) (ne_of_lt h2)
          simp [Matrix.single, hne1, hne2]
        · have hne1 : ¬ (ab.2 = p ∧ ab.1 = p) := fun h ↦ hab (Prod.ext h.2 h.1)
          have hne2 : ¬ (ab.1 = p ∧ ab.2 = p) := fun h ↦ hab (Prod.ext h.1 h.2)
          simp [Matrix.single, hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have he_ne : e1 p ≠ e1 q := fun h ↦ hpq (e1.injective h)
      rcases lt_trichotomy (e1 p) (e1 q) with hlt | heq | hgt
      · have hsum_pair :
            (∑ ab : (Fin g × Fin n) × (Fin g × Fin n),
              ((if ab.1 = ab.2 then (H ab.1 ab.1).re
                else if e1 ab.1 < e1 ab.2 then (H ab.1 ab.2).re
                else (H ab.2 ab.1).im : ℝ) : ℂ) *
              (if ab.1 = ab.2 then Matrix.single ab.1 ab.1 (1 : ℂ)
               else if e1 ab.1 < e1 ab.2 then Matrix.single ab.1 ab.2 1 + Matrix.single ab.2 ab.1 1
               else Complex.I • (Matrix.single ab.2 ab.1 1 - Matrix.single ab.1 ab.2 1)) p q) =
            ((H p q).re : ℂ) * 1 + ((H p q).im : ℂ) * Complex.I := by
          have hsupp : ∀ ab ∈ (Finset.univ : Finset ((Fin g × Fin n) × (Fin g × Fin n))),
              ab ∉ ({(p, q), (q, p)} : Finset _) →
              ((if ab.1 = ab.2 then (H ab.1 ab.1).re
                else if e1 ab.1 < e1 ab.2 then (H ab.1 ab.2).re
                else (H ab.2 ab.1).im : ℝ) : ℂ) *
              (if ab.1 = ab.2 then Matrix.single ab.1 ab.1 (1 : ℂ)
               else if e1 ab.1 < e1 ab.2 then Matrix.single ab.1 ab.2 1 + Matrix.single ab.2 ab.1 1
               else Complex.I •
                 (Matrix.single ab.2 ab.1 1 - Matrix.single ab.1 ab.2 1)) p q = 0 := by
            intro ab _ hab
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hab
            split_ifs with h1 h2
            · have hap : ¬ (ab.1 = p ∧ ab.1 = q) := fun h ↦ hpq (h.1.symm.trans h.2)
              simp [Matrix.single, hap]
            · have hne1 : ¬ (ab.1 = p ∧ ab.2 = q) := fun h ↦ hab.1 (Prod.ext h.1 h.2)
              have hne2 : ¬ (ab.2 = p ∧ ab.1 = q) := fun h ↦ hab.2 (Prod.ext h.2 h.1)
              simp [Matrix.single, hne1, hne2]
            · have hne1 : ¬ (ab.2 = p ∧ ab.1 = q) := fun h ↦ hab.2 (Prod.ext h.2 h.1)
              have hne2 : ¬ (ab.1 = p ∧ ab.2 = q) := fun h ↦ hab.1 (Prod.ext h.1 h.2)
              simp [Matrix.single, hne1, hne2]
          rw [← Finset.sum_subset (Finset.subset_univ {(p, q), (q, p)}) hsupp,
            Finset.sum_pair (fun h ↦ hpq (Prod.mk.inj h).1)]
          have hqp_not_lt : ¬ (e1 q < e1 p) := not_lt_of_gt hlt
          simp [hpq, Ne.symm hpq, hlt, hqp_not_lt, Matrix.single]
        rw [hsum_pair, mul_one]
        exact Complex.re_add_im (H p q)
      · exact absurd heq he_ne
      · have hsum_pair :
            (∑ ab : (Fin g × Fin n) × (Fin g × Fin n),
              ((if ab.1 = ab.2 then (H ab.1 ab.1).re
                else if e1 ab.1 < e1 ab.2 then (H ab.1 ab.2).re
                else (H ab.2 ab.1).im : ℝ) : ℂ) *
              (if ab.1 = ab.2 then Matrix.single ab.1 ab.1 (1 : ℂ)
               else if e1 ab.1 < e1 ab.2 then Matrix.single ab.1 ab.2 1 + Matrix.single ab.2 ab.1 1
               else Complex.I • (Matrix.single ab.2 ab.1 1 - Matrix.single ab.1 ab.2 1)) p q) =
            ((H q p).re : ℂ) * 1 + ((H q p).im : ℂ) * (-Complex.I) := by
          have hsupp : ∀ ab ∈ (Finset.univ : Finset ((Fin g × Fin n) × (Fin g × Fin n))),
              ab ∉ ({(q, p), (p, q)} : Finset _) →
              ((if ab.1 = ab.2 then (H ab.1 ab.1).re
                else if e1 ab.1 < e1 ab.2 then (H ab.1 ab.2).re
                else (H ab.2 ab.1).im : ℝ) : ℂ) *
              (if ab.1 = ab.2 then Matrix.single ab.1 ab.1 (1 : ℂ)
               else if e1 ab.1 < e1 ab.2 then Matrix.single ab.1 ab.2 1 + Matrix.single ab.2 ab.1 1
               else Complex.I •
                 (Matrix.single ab.2 ab.1 1 - Matrix.single ab.1 ab.2 1)) p q = 0 := by
            intro ab _ hab
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hab
            split_ifs with h1 h2
            · have hap : ¬ (ab.1 = p ∧ ab.1 = q) := fun h ↦ hpq (h.1.symm.trans h.2)
              simp [Matrix.single, hap]
            · have hne1 : ¬ (ab.1 = p ∧ ab.2 = q) := fun h ↦ hab.2 (Prod.ext h.1 h.2)
              have hne2 : ¬ (ab.2 = p ∧ ab.1 = q) := fun h ↦ hab.1 (Prod.ext h.2 h.1)
              simp [Matrix.single, hne1, hne2]
            · have hne1 : ¬ (ab.2 = p ∧ ab.1 = q) := fun h ↦ hab.1 (Prod.ext h.2 h.1)
              have hne2 : ¬ (ab.1 = p ∧ ab.2 = q) := fun h ↦ hab.2 (Prod.ext h.1 h.2)
              simp [Matrix.single, hne1, hne2]
          rw [← Finset.sum_subset (Finset.subset_univ {(q, p), (p, q)}) hsupp,
            Finset.sum_pair (fun h ↦ hpq (Prod.mk.inj h).2)]
          have hpq_not_lt : ¬ (e1 p < e1 q) := not_lt_of_gt hgt
          simp [hpq, Ne.symm hpq, hgt, hpq_not_lt, Matrix.single]
        rw [hsum_pair]
        have hconj := congr_fun (congr_fun hH.eq q) p
        simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hconj
        rw [← hconj]
        apply Complex.ext <;> simp
  let H_comb (x : Fin N → ℝ) : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ :=
    ∑ idx : Fin N, (x idx : ℂ) • H_basis idx
  have hH_comb_herm : ∀ x : Fin N → ℝ, (H_comb x).IsHermitian := by
    intro x
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (hH_basis_herm idx).eq, RCLike.star_def, Complex.conj_ofReal]
  let γ : (Fin N → ℝ) → UGrp := fun x ↦
    ⟨Matrix.cayley (H_comb x), (hH_comb_herm x).cayley_mem_unitaryGroup⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have hH_cont : Continuous H_comb := by
      change Continuous fun x : Fin N → ℝ ↦ ∑ idx : Fin N, (x idx : ℂ) • H_basis idx
      refine Finset.induction_on Finset.univ ?_ ?_
      · simp [continuous_const]
      · intro idx s hnot_mem ih
        simp only [Finset.sum_insert hnot_mem]
        exact ((Complex.continuous_ofReal.comp (continuous_apply idx)).smul continuous_const).add ih
    have hdet_ne : ∀ x : Fin N → ℝ, Matrix.det (1 - Complex.I • H_comb x) ≠ 0 :=
      fun x ↦ (hH_comb_herm x).isUnit_det_one_sub_I_smul.ne_zero
    simp_rw [Matrix.cayley_def]
    have hI_cont : Continuous fun _ : Fin N → ℝ ↦ (Complex.I : ℂ) := continuous_const
    refine Continuous.mul (continuous_const.add (hI_cont.smul hH_cont)) ?_
    exact continuous_iff_continuousAt.mpr fun x ↦
      (continuous_const.sub (hI_cont.smul hH_cont)).continuousAt.matrix_inv (hdet_ne x)
  have hfiber_null : ∀ U : UGrp, volume {x : Fin N → ℝ | γ x * U ∈ E} = 0 := by
    intro U
    have hex_H : ∃ H : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ,
        ∃ hH : H.IsHermitian,
          (⟨Matrix.cayley H, hH.cayley_mem_unitaryGroup⟩ : UGrp) * U ∉ E := by
      let W : UGrp := U₀ * U⁻¹
      have hWU : W * U = U₀ := inv_mul_cancel_right U₀ U
      have hW_mem : (W : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) ∈
          Matrix.unitaryGroup (Fin g × Fin n) ℂ := W.2
      have hW_norm : IsStarNormal (W : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) :=
        ⟨by
          rw [Commute, SemiconjBy, Matrix.mem_unitaryGroup_iff.mp hW_mem,
            Matrix.mem_unitaryGroup_iff'.mp hW_mem]⟩
      obtain ⟨V_mat, hV_mem, eigenvalues, hW_eq⟩ :=
        Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal
          (W : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ)
      let V_eig : Matrix.unitaryGroup (Fin g × Fin n) ℂ := ⟨V_mat, hV_mem⟩
      have hV1 : (V_eig : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) *
          star (V_eig : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hV_mem
      have hV2 : star (V_eig : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) *
          (V_eig : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hV_mem
      have hW_diag : (W : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) =
          (V_eig : Matrix _ _ ℂ) * Matrix.diagonal eigenvalues *
            star (V_eig : Matrix _ _ ℂ) := by
        calc (W : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ)
            = ((V_eig : Matrix _ _ ℂ) * star (V_eig : Matrix _ _ ℂ)) *
                (W : Matrix _ _ ℂ) *
                ((V_eig : Matrix _ _ ℂ) * star (V_eig : Matrix _ _ ℂ)) := by
              rw [hV1, Matrix.one_mul, Matrix.mul_one]
          _ = (V_eig : Matrix _ _ ℂ) *
                (star (V_eig : Matrix _ _ ℂ) * (W : Matrix _ _ ℂ) * (V_eig : Matrix _ _ ℂ)) *
                star (V_eig : Matrix _ _ ℂ) := by
              simp only [Matrix.mul_assoc]
          _ = (V_eig : Matrix _ _ ℂ) * Matrix.diagonal eigenvalues *
                star (V_eig : Matrix _ _ ℂ) := by
              rw [hW_eq]
      have heig_unit : ∀ k : Fin g × Fin n, ‖eigenvalues k‖ = 1 := by
        intro k
        have hD_unit : Matrix.diagonal eigenvalues ∈
            Matrix.unitaryGroup (Fin g × Fin n) ℂ := by
          rw [← hW_eq]
          exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (star V_eig).2 hW_mem) hV_mem
        have hkk := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hD_unit) k) k
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply,
          ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ] at hkk
        have hsq : ‖eigenvalues k‖ ^ 2 = 1 := by
          have := congrArg Complex.re hkk
          simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re, Complex.one_re] at this
          exact this
        nlinarith [norm_nonneg (eigenvalues k)]
      have happrox_scalar : ∀ z : ℂ, ‖z‖ = 1 →
          Filter.Tendsto (fun m : ℕ ↦
            let r : ℝ := if z = -1 then (m + 1 : ℝ) else ((z - 1) / (Complex.I * (z + 1))).re
            (1 + Complex.I * (r : ℂ)) / (1 - Complex.I * (r : ℂ))) Filter.atTop (𝓝 z) := by
        intro z hz
        by_cases hzm1 : z = -1
        · subst hzm1
          simp only [↓reduceIte]
          have heq : ∀ m : ℕ,
              ((1 : ℂ) + Complex.I * ((m + 1 : ℝ) : ℂ)) /
                (1 - Complex.I * ((m + 1 : ℝ) : ℂ)) =
              -1 + 2 * ((1 : ℂ) - Complex.I * ((m + 1 : ℝ) : ℂ))⁻¹ := by
            intro m
            have hne : (1 : ℂ) - Complex.I * ((m + 1 : ℝ) : ℂ) ≠ 0 := by
              intro h0; have := congrArg Complex.re h0; simp at this
            field_simp [hne]; ring
          simp_rw [heq]
          have hneg1 : (-1 : ℂ) = (-1 : ℂ) + (2 : ℂ) * (0 : ℂ) := by ring
          conv_rhs => rw [hneg1]
          refine Filter.Tendsto.add (f := fun _ : ℕ ↦ (-1 : ℂ))
            (g := fun m : ℕ ↦ (2 : ℂ) * ((1 : ℂ) - Complex.I * ((m + 1 : ℝ) : ℂ))⁻¹)
            tendsto_const_nhds
            (Filter.Tendsto.mul (tendsto_const_nhds (x := (2 : ℂ)))
              ((tendsto_inv₀_cobounded'.mono_right nhdsWithin_le_nhds).comp ?_))
          rw [← tendsto_norm_atTop_iff_cobounded]
          refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
          refine ⟨Nat.ceil (max B 0), fun m hm ↦ ?_⟩
          have hmR : max B 0 ≤ (m : ℝ) := Nat.ceil_le.mp hm
          have hnorm_ge : (m + 1 : ℝ) ≤ ‖(1 : ℂ) - Complex.I * ((m + 1 : ℝ) : ℂ)‖ := by
            calc (m + 1 : ℝ) = |Complex.im ((1 : ℂ) - Complex.I * ((m + 1 : ℝ) : ℂ))| := by
                  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
                    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
                    zero_add, zero_sub, abs_neg]
                  exact (abs_of_pos (by positivity : (0 : ℝ) < m + 1)).symm
              _ ≤ ‖(1 : ℂ) - Complex.I * ((m + 1 : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
          linarith [le_max_left B 0]
        · simp only [hzm1, ↓reduceIte]
          have hz1 : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
          have h1z : (1 : ℂ) + z ≠ 0 := by rw [add_comm]; exact hz1
          have hpure_real : ((z - 1) / (Complex.I * (z + 1))).im = 0 := by
            have hconj_z : star z = z⁻¹ := by
              refine eq_inv_of_mul_eq_one_left ?_
              rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_one]
              congr 1; rw [Complex.normSq_eq_norm_sq, hz, one_pow]
            have hquot_conj : star ((z - 1) / (Complex.I * (z + 1))) =
                (z - 1) / (Complex.I * (z + 1)) := by
              rw [star_div₀, star_sub, star_one, star_mul, star_add, star_one, hconj_z]
              have hstarI : star Complex.I = -Complex.I := by simp [RCLike.star_def]
              rw [hstarI]
              have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
              field_simp [hz_ne, hz1, h1z, Complex.I_ne_zero]; ring
            have him := congrArg Complex.im hquot_conj
            simp only [RCLike.star_def, Complex.conj_im] at him
            linarith
          have hr_eq : (((((z - 1) / (Complex.I * (z + 1))).re : ℝ) : ℂ)) =
              (z - 1) / (Complex.I * (z + 1)) := by
            apply Complex.ext <;> simp [hpure_real]
          rw [hr_eq]
          have hval : (1 + Complex.I * ((z - 1) / (Complex.I * (z + 1)))) /
              (1 - Complex.I * ((z - 1) / (Complex.I * (z + 1)))) = z := by
            field_simp [hz1, Complex.I_ne_zero]; ring
          rw [hval]
          exact tendsto_const_nhds
      let d_seq (m : ℕ) (k : Fin g × Fin n) : ℝ :=
        if eigenvalues k = -1 then (m + 1 : ℝ)
        else ((eigenvalues k - 1) / (Complex.I * (eigenvalues k + 1))).re
      let H_seq (m : ℕ) : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ :=
        (V_eig : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (d_seq m k : ℂ)) *
          star (V_eig : Matrix _ _ ℂ)
      have hH_herm (m : ℕ) : (H_seq m).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          ← Matrix.mul_assoc]
        congr 2
        · exact star_star _
        · ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, apply_ite, star_zero,
            RCLike.star_def, Complex.conj_ofReal]
          split_ifs <;> simp_all
      have hcayley_H (m : ℕ) : Matrix.cayley (H_seq m) =
          (V_eig : Matrix _ _ ℂ) *
            Matrix.diagonal (fun k ↦
              (1 + Complex.I * (d_seq m k : ℂ)) / (1 - Complex.I * (d_seq m k : ℂ))) *
            star (V_eig : Matrix _ _ ℂ) := by
        dsimp only [H_seq]
        rw [Matrix.cayley_conj hV1 hV2, Matrix.cayley_diagonal_ofReal]
        congr 2; ext k j
        simp only [Matrix.diagonal_apply]
        split_ifs with hkj
        · subst hkj
          rw [mul_comm Complex.I, ← Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp]
        · rfl
      have ht_U : Filter.Tendsto (fun m : ℕ ↦
          (⟨Matrix.cayley (H_seq m), (hH_herm m).cayley_mem_unitaryGroup⟩ : UGrp) * U)
          Filter.atTop (𝓝 U₀) := by
        rw [← hWU]
        refine Filter.Tendsto.mul ?_ tendsto_const_nhds
        rw [tendsto_subtype_rng]
        change Filter.Tendsto (fun m ↦ Matrix.cayley (H_seq m)) Filter.atTop
          (𝓝 (W : Matrix _ _ ℂ))
        simp_rw [hcayley_H, hW_diag]
        refine Filter.Tendsto.mul (Filter.Tendsto.mul tendsto_const_nhds ?_) tendsto_const_nhds
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte]
          exact happrox_scalar (eigenvalues i) (heig_unit i)
        · simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
          exact tendsto_const_nhds
      have hE_open : IsOpen Eᶜ :=
        isOpen_ne_fun ((MvPolynomial.continuous_eval (p := P)).comp
          ((matrixTupleCoordEquiv g n).toContinuousLinearEquiv.continuous.comp hproj_cont))
          continuous_const
      obtain ⟨m₀, hm₀⟩ := (ht_U.eventually (hE_open.mem_nhds hU₀)).exists
      exact ⟨H_seq m₀, hH_herm m₀, hm₀⟩
    rcases hex_H with ⟨H, hH, hHU⟩
    obtain ⟨x₀, hx₀⟩ := hH_span H hH
    let D : ℕ := P.totalDegree
    let M_mv : Matrix (Fin g × Fin n) (Fin g × Fin n) (MvPolynomial (Fin N) ℂ) :=
      (1 : Matrix _ _ (MvPolynomial (Fin N) ℂ)) -
        Complex.I • (∑ idx : Fin N,
          (MvPolynomial.X idx : MvPolynomial (Fin N) ℂ) • (H_basis idx).map MvPolynomial.C)
    let N_mv : Matrix (Fin g × Fin n) (Fin g × Fin n) (MvPolynomial (Fin N) ℂ) :=
      ((1 : Matrix _ _ (MvPolynomial (Fin N) ℂ)) +
        Complex.I • (∑ idx : Fin N,
          (MvPolynomial.X idx : MvPolynomial (Fin N) ℂ) • (H_basis idx).map MvPolynomial.C)) *
        M_mv.adjugate
    let det_mv : MvPolynomial (Fin N) ℂ := M_mv.det
    have hcayley_mv : ∀ x : Fin N → ℝ,
        (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) det_mv) • Matrix.cayley (H_comb x) =
          N_mv.map (MvPolynomial.aeval fun idx ↦ (x idx : ℂ)) := by
      intro x
      have hM_map : M_mv.map (MvPolynomial.aeval fun idx ↦ (x idx : ℂ)) =
          1 - Complex.I • H_comb x := by
        ext p q
        simp [M_mv, H_comb, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul]
      have hdet_eq : MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) det_mv =
          Matrix.det (1 - Complex.I • H_comb x) := by
        change (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ))).toRingHom (M_mv.det) = _
        rw [RingHom.map_det]; congr 1
      have hunit := (hH_comb_herm x).isUnit_det_one_sub_I_smul
      have hinv : (1 - Complex.I • H_comb x)⁻¹ =
          (Matrix.det (1 - Complex.I • H_comb x))⁻¹ • (1 - Complex.I • H_comb x).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have hadj_map : M_mv.adjugate.map (MvPolynomial.aeval fun idx ↦ (x idx : ℂ)) =
          (1 - Complex.I • H_comb x).adjugate := by
        rw [← hM_map]
        exact RingHom.map_adjugate (MvPolynomial.aeval fun idx ↦ (x idx : ℂ)).toRingHom M_mv
      have hplus_map :
          ((1 : Matrix _ _ (MvPolynomial (Fin N) ℂ)) +
            Complex.I • (∑ idx : Fin N,
              (MvPolynomial.X idx : MvPolynomial (Fin N) ℂ) • (H_basis idx).map MvPolynomial.C)).map
            (MvPolynomial.aeval fun idx ↦ (x idx : ℂ)) =
          1 + Complex.I • H_comb x := by
        ext p q
        simp [H_comb, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul]
      rw [Matrix.cayley_def, hinv, Matrix.mul_smul, smul_smul, hdet_eq,
        mul_inv_cancel₀ hunit.ne_zero, one_smul]
      dsimp only [N_mv]
      rw [Matrix.map_mul, hplus_map, hadj_map]
    let Q_mv : MvPolynomial (Fin N) ℂ :=
      ∑ d ∈ P.support,
        MvPolynomial.C (P.coeff d) * det_mv ^ (D - ∑ v ∈ d.support, d v) *
          ∏ v ∈ d.support,
            (∑ p : Fin g × Fin n,
              N_mv (v.1, v.2.1) p *
                MvPolynomial.C
                  ((U : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ) p
                    ((⟨0, hg⟩ : Fin g), v.2.2))) ^ d v
    have hQ_eval : ∀ x : Fin N → ℝ,
        MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) Q_mv =
          (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) det_mv) ^ D *
            MvPolynomial.aeval
              (matrixTupleCoordEquiv g n (proj (γ x * U))) P := by
      intro x
      rw [MvPolynomial.aeval_def (p := P), MvPolynomial.eval₂_eq']
      simp only [Q_mv, map_sum, map_mul, MvPolynomial.aeval_C, map_pow, map_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdeg_le : ∑ v ∈ d.support, d v ≤ D := by
        have := Finset.le_sup (f := fun s : (Fin g × Fin n × Fin n) →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
        simpa [D, MvPolynomial.totalDegree, Finsupp.sum] using this
      have hdet_split : (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) det_mv) ^ D =
          (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) det_mv) ^ (D - ∑ v ∈ d.support, d v) *
            ∏ v ∈ d.support, (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) det_mv) ^ d v := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hdeg_le]
      have hrearr : ∀ a b c f : ℂ, a * b * (c * f) = c * a * (b * f) := fun _ _ _ _ ↦ by ring
      rw [hdet_split, hrearr]
      congr 1
      have hprod_univ :
          (∏ i : Fin g × Fin n × Fin n,
            (matrixTupleCoordEquiv g n (proj (γ x * U)) i) ^ d i) =
          ∏ v ∈ d.support,
            (matrixTupleCoordEquiv g n (proj (γ x * U)) v) ^ d v :=
        (Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi]).symm
      rw [hprod_univ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← mul_pow]
      congr 1
      have hcoord : matrixTupleCoordEquiv g n (proj (γ x * U)) v =
          ((Matrix.cayley (H_comb x) * (U : Matrix (Fin g × Fin n) (Fin g × Fin n) ℂ))
            (v.1, v.2.1) ((⟨0, hg⟩ : Fin g), v.2.2)) := rfl
      rw [hcoord, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hadj_pq := congr_fun (congr_fun (hcayley_mv x) (v.1, v.2.1)) p
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hadj_pq
      rw [← mul_assoc, hadj_pq]; rfl
    have hQ_ne : Q_mv ≠ 0 := by
      intro hQ0
      have h0 := hQ_eval x₀
      rw [hQ0, map_zero] at h0
      have hdet_x0 : MvPolynomial.aeval (fun idx ↦ (x₀ idx : ℂ)) det_mv ≠ 0 := by
        have hdet_eq : MvPolynomial.aeval (fun idx ↦ (x₀ idx : ℂ)) det_mv =
            Matrix.det (1 - Complex.I • H_comb x₀) := by
          change (MvPolynomial.aeval (fun idx ↦ (x₀ idx : ℂ))).toRingHom (M_mv.det) = _
          rw [RingHom.map_det]; congr 1; ext p q
          simp [M_mv, H_comb, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, map_sum,
            map_mul]
        rw [hdet_eq]; exact (hH_comb_herm x₀).isUnit_det_one_sub_I_smul.ne_zero
      have hγ_x0 : γ x₀ = ⟨Matrix.cayley H, hH.cayley_mem_unitaryGroup⟩ :=
        Subtype.ext (by
          change (H_comb x₀).cayley = H.cayley
          dsimp only [H_comb]; rw [hx₀])
      have hPx0 : MvPolynomial.aeval
          (matrixTupleCoordEquiv g n (proj (γ x₀ * U))) P ≠ 0 := by
        rw [hγ_x0]; exact hHU
      exact mul_ne_zero (pow_ne_zero D hdet_x0) hPx0 h0.symm
    have hsub_null : {x : Fin N → ℝ | γ x * U ∈ E} ⊆
        {x : Fin N → ℝ | MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) Q_mv = 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hQ_eval]
      have hP0 : MvPolynomial.aeval
          (matrixTupleCoordEquiv g n (proj (γ x * U))) P = 0 := hx
      rw [hP0, mul_zero]
    generalize hQ_def : Q_mv = Q' at hQ_ne hsub_null
    have hQ'_null :
        volume {x : Fin N → ℝ | MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) Q' = 0} = 0 := by
      obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
      have hd₀_ne : Q'.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
      by_cases hre0 : (Q'.coeff d₀).re ≠ 0
      · let Q_re : MvPolynomial (Fin N) ℝ :=
          ∑ d ∈ Q'.support, MvPolynomial.monomial d (Q'.coeff d).re
        have hQ_re_ne : Q_re ≠ 0 := by
          intro h0
          have hc := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff d₀) h0
          simp only [Q_re, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
            Finset.sum_ite_eq', hd₀, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
          exact hre0 hc
        refine measure_mono_null (fun x hx ↦ ?_)
          (volume_setOf_mvPolynomial_aeval_eq_zero_real (P := Q_re) hQ_re_ne)
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have hre_eval : (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) Q').re =
            MvPolynomial.aeval x Q_re := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          simp only [Q_re, map_sum, MvPolynomial.aeval_monomial]
          change Complex.reAddGroupHom (∑ d ∈ Q'.support, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hprod_ofReal : (∏ i : Fin N, (x i : ℂ) ^ d i) =
              ((∏ i : Fin N, x i ^ d i : ℝ) : ℂ) := by
            push_cast; rfl
          have hsupp_prod : (∏ i : Fin N, x i ^ d i) = d.prod fun i k ↦ x i ^ k :=
            (Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
              simp [Finsupp.notMem_support_iff.mp hi]).symm
          change ((algebraMap ℂ ℂ (Q'.coeff d)) * (∏ i : Fin N, (x i : ℂ) ^ d i)).re =
            (algebraMap ℝ ℝ (Q'.coeff d).re) * (d.prod fun i k ↦ x i ^ k)
          rw [hprod_ofReal, hsupp_prod]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          rfl
        rw [← hre_eval, hx, Complex.zero_re]
      · have him0 : (Q'.coeff d₀).im ≠ 0 := fun him ↦
          hd₀_ne (Complex.ext (not_not.mp hre0) him)
        let Q_im : MvPolynomial (Fin N) ℝ :=
          ∑ d ∈ Q'.support, MvPolynomial.monomial d (Q'.coeff d).im
        have hQ_im_ne : Q_im ≠ 0 := by
          intro h0
          have hc := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff d₀) h0
          simp only [Q_im, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
            Finset.sum_ite_eq', hd₀, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
          exact him0 hc
        refine measure_mono_null (fun x hx ↦ ?_)
          (volume_setOf_mvPolynomial_aeval_eq_zero_real (P := Q_im) hQ_im_ne)
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have him_eval : (MvPolynomial.aeval (fun idx ↦ (x idx : ℂ)) Q').im =
            MvPolynomial.aeval x Q_im := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          simp only [Q_im, map_sum, MvPolynomial.aeval_monomial]
          change Complex.imAddGroupHom (∑ d ∈ Q'.support, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hprod_ofReal : (∏ i : Fin N, (x i : ℂ) ^ d i) =
              ((∏ i : Fin N, x i ^ d i : ℝ) : ℂ) := by
            push_cast; rfl
          have hsupp_prod : (∏ i : Fin N, x i ^ d i) = d.prod fun i k ↦ x i ^ k :=
            (Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
              simp [Finsupp.notMem_support_iff.mp hi]).symm
          change ((algebraMap ℂ ℂ (Q'.coeff d)) * (∏ i : Fin N, (x i : ℂ) ^ d i)).im =
            (algebraMap ℝ ℝ (Q'.coeff d).im) * (d.prod fun i k ↦ x i ^ k)
          rw [hprod_ofReal, hsupp_prod]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
          rfl
        rw [← him_eval, hx, Complex.zero_im]
    exact measure_mono_null hsub_null hQ'_null
  let box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox_vol : volume box = 1 := by
    dsimp only [box]
    rw [MeasureTheory.volume_pi_pi]
    simp
  let ν : Measure (Fin N → ℝ) := volume.restrict box
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, hbox_vol]⟩
  let S_prod : Set ((Fin N → ℝ) × UGrp) := {p | γ p.1 * p.2 ∈ E}
  have hS_meas : MeasurableSet S_prod :=
    hmeas_E.preimage ((hγ_cont.comp continuous_fst).mul continuous_snd).measurable
  have hFubini1 : (ν.prod μ) S_prod = μ E := by
    rw [Measure.prod_apply hS_meas]
    have hsec : ∀ x : Fin N → ℝ, μ (Prod.mk x ⁻¹' S_prod) = μ E := by
      intro x
      have hpre : Prod.mk x ⁻¹' S_prod = (fun U : UGrp ↦ γ x * U) ⁻¹' E := rfl
      rw [hpre, MeasureTheory.measure_preimage_mul]
    simp_rw [hsec, lintegral_const, measure_univ, mul_one]
  have hFubini2 : (ν.prod μ) S_prod = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards with U
    have hpre : (fun x : Fin N → ℝ ↦ (x, U)) ⁻¹' S_prod = {x : Fin N → ℝ | γ x * U ∈ E} := rfl
    rw [hpre]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq (hfiber_null U))) bot_le
  rw [← hFubini1, hFubini2]

/-- Deterministic counting lower bound for `wieLength`: if `2 ≤ g`, `2 ≤ n`, and
`wordSpan A L = ⊤`, then `n ^ 2 ≤ g ^ L`, and hence `2 * Real.logb g n ≤ L`. -/
theorem two_mul_logb_le_of_wordSpan_eq_top {g n L : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hspan : wordSpan A L = ⊤) :
    2 * Real.logb g n ≤ L := by
  let ψ : ((Fin L → Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun f ↦ ∑ w : Fin L → Fin g, f w • wordProd A w
      map_add' := fun f₁ f₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hsurj : Function.Surjective ψ := by
    intro M
    have hM : M ∈ Submodule.span ℂ (Set.range (wordProd A (k := L))) := by
      rw [← wordSpan_def, hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hM
    refine ⟨fun w ↦ c w, ?_⟩
    dsimp [ψ]
    rw [Finsupp.sum_fintype c (fun i a ↦ a • wordProd A i) (fun _ ↦ zero_smul ℂ _)] at hc
    exact hc
  have hfin_dom : Module.finrank ℂ ((Fin L → Fin g) → ℂ) = g ^ L := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
  have hfin_cod : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq]
  have hle_fin : n ^ 2 ≤ g ^ L := by
    have h1 := LinearMap.finrank_range_le ψ
    rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_dom, hfin_cod] at h1
  have hlogg : 0 < Real.log g := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log ((n : ℝ) ^ 2) ≤ Real.log ((g : ℝ) ^ L) :=
    Real.log_le_log (pow_pos hn_pos 2) (by exact_mod_cast hle_fin)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog_le
  rw [Real.logb, mul_div_assoc', div_le_iff₀ hlogg]
  exact hlog_le

/-- Deterministic lower bound for `wieLength` and `eventuallyFullKrausRankIndex`: for every
Wie-generating tuple `A : Fin g → Matrix (Fin n) (Fin n) ℂ` (`2 ≤ g`, `2 ≤ n`),
`2 * Real.logb g n ≤ wieLength A`. -/
theorem two_mul_logb_le_wieLength {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hgen : IsWieGeneratingSystem A) :
    2 * Real.logb g n ≤ wieLength A :=
  two_mul_logb_le_of_wordSpan_eq_top hg hn (wordSpan_wieLength_eq_top hgen)

/-- Deterministic counting lower bound for `primitivityIndex` (Sanz et al. 2010): if `2 ≤ g`,
`2 ≤ n`, `A ∈ krausSet n g`, and `Φ = krausChannel A hA` is primitive with `q = primitivityIndex Φ`,
then `n ^ 2 ≤ (g ^ q) ^ 2` (`n ≤ g ^ q`), and hence `Real.logb g n ≤ primitivityIndex Φ`. -/
theorem logb_le_primitivityIndex {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ krausSet n g)
    (hprim : IsPrimitiveChannel (krausChannel A hA)) :
    Real.logb g n ≤ primitivityIndex (krausChannel A hA) := by
  classical
  set Φ := krausChannel A hA
  set q := primitivityIndex Φ
  obtain ⟨q₀, hq₀1, hq₀_posdef⟩ := hprim
  have hmem := Nat.sInf_mem (⟨q₀, hq₀1, hq₀_posdef⟩ : {l : ℕ | 1 ≤ l ∧
    ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ ≠ 0 →
      (CStarMatrix.ofMatrix.symm ((Φ^[l]) (CStarMatrix.ofMatrix ρ))).PosDef}.Nonempty)
  change 1 ≤ q ∧ ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ ≠ 0 →
    (CStarMatrix.ofMatrix.symm ((Φ^[q]) (CStarMatrix.ofMatrix ρ))).PosDef at hmem
  let gen : (Fin q → Fin g) → (Fin n → ℂ) :=
    fun w ↦ (wordProd A w)ᴴ *ᵥ Pi.single ⟨0, by omega⟩ 1
  let E : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range gen)
  have hE_top : E = ⊤ := by
    by_contra hne
    have hfin_lt : Module.finrank ℂ E < Module.finrank ℂ (Fin n → ℂ) := Submodule.finrank_lt hne
    rw [Module.finrank_pi, Fintype.card_fin] at hfin_lt
    have hex_orth : ∃ u : Fin n → ℂ, u ≠ 0 ∧ ∀ x ∈ E, (star x ⬝ᵥ u) = 0 := by
      let φ : (Fin n → ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ) :=
        { toFun := fun v ↦
            { toFun := fun x ↦ x.1 ⬝ᵥ v
              map_add' := fun x y ↦ add_dotProduct x.1 y.1 v
              map_smul' := fun c x ↦ by
                simp only [SetLike.val_smul, RingHom.id_apply, smul_dotProduct, smul_eq_mul] }
          map_add' := fun v₁ v₂ ↦ by ext x; exact dotProduct_add x.1 v₁ v₂
          map_smul' := fun c v ↦ by
            ext x
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, dotProduct_smul,
              smul_eq_mul, RingHom.id_apply] }
      have hker_ne : LinearMap.ker φ ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
        have hfin := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_linearMap, Module.finrank_self,
          mul_one] at hfin
        omega
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨star v, star_ne_zero.mpr hv_ne, fun x hx ↦ ?_⟩
      have hv0 : x ⬝ᵥ v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨x, hx⟩
      calc star x ⬝ᵥ star v
          = star (x ⬝ᵥ v) := by simp [dotProduct, mul_comm]
        _ = 0 := by rw [hv0, star_zero]
    obtain ⟨u, hu_ne, hu_orth⟩ := hex_orth
    let ρ : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec u (star u)
    have hρ_psd : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
    have hρ_ne : ρ ≠ 0 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hu_ne
      intro h0
      have hkk := congr_fun (congr_fun h0 k) k
      simp only [ρ, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Matrix.zero_apply,
        Complex.mul_conj] at hkk
      have hnorm0 : Complex.normSq (u k) = 0 := by exact_mod_cast hkk
      exact hk (Complex.normSq_eq_zero.mp hnorm0)
    have hposdef := hmem.2 ρ hρ_psd hρ_ne
    let e₀ : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h00 := congr_fun h0 ⟨0, by omega⟩
      simp [e₀] at h00
    have hpos := hposdef.dotProduct_mulVec_pos he₀_ne
    have hzero : (star e₀ ⬝ᵥ
        ((CStarMatrix.ofMatrix.symm ((Φ^[q]) (CStarMatrix.ofMatrix ρ))) *ᵥ e₀)) = 0 := by
      have hiter : CStarMatrix.ofMatrix.symm ((Φ^[q]) (CStarMatrix.ofMatrix ρ)) =
          ∑ w : Fin q → Fin g, wordProd A w * ρ * (wordProd A w)ᴴ := by
        dsimp [Φ]
        rw [krausChannel_iterate_apply]
        simp
      rw [hiter, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hxw : gen w ∈ E := Submodule.subset_span ⟨w, rfl⟩
      have hdot : star (gen w) ⬝ᵥ u = 0 := hu_orth _ hxw
      have hdot' : star u ⬝ᵥ gen w = 0 := by
        calc star u ⬝ᵥ gen w
            = star (star (gen w) ⬝ᵥ u) := by simp [dotProduct, mul_comm]
          _ = 0 := by rw [hdot, star_zero]
      have hρv : ρ *ᵥ ((wordProd A w)ᴴ *ᵥ e₀) = 0 := by
        change ρ *ᵥ gen w = 0
        ext i
        simp only [ρ, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.zero_apply]
        calc ∑ j, u i * star (u j) * gen w j
            = ∑ j, u i * (star (u j) * gen w j) := by
              refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
          _ = u i * ∑ j, star (u j) * gen w j := by rw [← Finset.mul_sum]
          _ = u i * (star u ⬝ᵥ gen w) := rfl
          _ = 0 := by rw [hdot', mul_zero]
      have hterm : (wordProd A w * ρ * (wordProd A w)ᴴ) *ᵥ e₀ = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hρv,
          Matrix.mulVec_zero]
      rw [hterm, dotProduct_zero]
    rw [hzero] at hpos
    exact lt_irrefl (0 : ℂ) hpos
  let ψ : ((Fin q → Fin g) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f ↦ ∑ w : Fin q → Fin g, f w • gen w
      map_add' := fun f₁ f₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hsurj : Function.Surjective ψ := by
    intro v
    have hv : v ∈ Submodule.span ℂ (Set.range gen) := by
      change v ∈ E
      rw [hE_top]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    refine ⟨fun w ↦ c w, ?_⟩
    dsimp [ψ]
    rw [Finsupp.sum_fintype c (fun i a ↦ a • gen i) (fun _ ↦ zero_smul ℂ _)] at hc
    exact hc
  have hfin_dom : Module.finrank ℂ ((Fin q → Fin g) → ℂ) = g ^ q := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
  have hfin_cod : Module.finrank ℂ (Fin n → ℂ) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hle_fin : n ≤ g ^ q := by
    have h1 := LinearMap.finrank_range_le ψ
    rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_dom, hfin_cod] at h1
  have hlogg : 0 < Real.log g := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((g : ℝ) ^ q) :=
    Real.log_le_log hn_pos (by exact_mod_cast hle_fin)
  rw [Real.log_pow] at hlog_le
  rw [Real.logb, div_le_iff₀ hlogg]
  exact hlog_le

/-- Generic Wie-length `Θ(log n)` bounds (`cor:generic_Kraus_quantum_channels`): for `2 ≤ g`
and `2 ≤ n`, with probability `1` under the Arveson Haar–Stinespring measure on `W_{n,g}`, a random
Kraus tuple `A` generates `M_n(ℂ)` with `2 * Real.logb g n ≤ wieLength A` and
`wieLength A ≤ 2 * Nat.clog g n`. -/
theorem generic_kraus_wieLength_le {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n) :
    arvesonKrausMeasure g n (by omega)
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ¬ IsWieGeneratingSystem A ∨
          ¬ (2 * Real.logb g n ≤ (wieLength A : ℝ)) ∨
          2 * Nat.clog g n < wieLength A} = 0 := by
  obtain ⟨words, hpoly_ne⟩ := exists_words_wordVecDetPoly_ne_zero (n := n) hg (by omega)
  have hsub : {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ¬ IsWieGeneratingSystem A ∨
          ¬ (2 * Real.logb g n ≤ (wieLength A : ℝ)) ∨
          2 * Nat.clog g n < wieLength A} ⊆
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        MvPolynomial.aeval (matrixTupleCoordEquiv g n A) (wordVecDetPoly words) = 0} := by
    intro A hA
    rw [Set.mem_ofPred_eq, aeval_wordVecDetPoly]
    by_contra hdet
    have hgen : IsWieGeneratingSystem A := isWieGeneratingSystem_of_wordVecMatrix_det_ne_zero hdet
    have hlow : 2 * Real.logb g n ≤ (wieLength A : ℝ) := two_mul_logb_le_wieLength hg hn hgen
    have hle : wieLength A ≤ 2 * Nat.clog g n :=
      wieLength_le_of_wordVecMatrix_det_ne_zero hdet
    rcases hA with hnot_gen | hnot_low | hgt
    · exact hnot_gen hgen
    · exact hnot_low hlow
    · omega
  exact measure_mono_null hsub
    (arvesonKrausMeasure_zeroLocus_eq_zero (by omega) (wordVecDetPoly words) hpoly_ne)

/-- Generic primitivity index `Θ(log n)` bounds (`cor:generic_Kraus_quantum_channels`): for `2 ≤ g`
and `2 ≤ n`, with probability `1` under the Arveson Haar–Stinespring measure on `W_{n,g}`, the
quantum channel `krausChannel A hA` is primitive with
`Real.logb g n ≤ primitivityIndex (krausChannel A hA)` and
`primitivityIndex (krausChannel A hA) ≤ 2 * Nat.clog g n`. -/
theorem generic_quantum_channel_primitivityIndex {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n) :
    arvesonKrausMeasure g n (by omega)
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ∃ hA : A ∈ krausSet n g,
          ¬ IsPrimitiveChannel (krausChannel A hA) ∨
            ¬ (Real.logb g n ≤ (primitivityIndex (krausChannel A hA) : ℝ)) ∨
            2 * Nat.clog g n < primitivityIndex (krausChannel A hA)} = 0 := by
  have hsub : {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ∃ hA : A ∈ krausSet n g,
          ¬ IsPrimitiveChannel (krausChannel A hA) ∨
            ¬ (Real.logb g n ≤ (primitivityIndex (krausChannel A hA) : ℝ)) ∨
            2 * Nat.clog g n < primitivityIndex (krausChannel A hA)} ⊆
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ¬ IsWieGeneratingSystem A ∨
          ¬ (2 * Real.logb g n ≤ (wieLength A : ℝ)) ∨
          2 * Nat.clog g n < wieLength A} := by
    rintro A ⟨hA, hbad⟩
    by_contra hgood
    rw [Set.mem_ofPred_eq, not_or, not_or, not_not, not_not, not_lt] at hgood
    obtain ⟨hprim, hle⟩ := primitivityIndex_le_wieLength hn hA hgood.1
    have hlow : Real.logb g n ≤ (primitivityIndex (krausChannel A hA) : ℝ) :=
      logb_le_primitivityIndex hg hn hA hprim
    rcases hbad with hnot_prim | hnot_low | hgt
    · exact hnot_prim hprim
    · exact hnot_low hlow
    · omega
  exact measure_mono_null hsub (generic_kraus_wieLength_le hg hn)

/-- For every primitive quantum channel on `M_n(ℂ)` with Kraus operators `A`, both
`eventuallyFullKrausRankIndex (krausChannel A hA)` and `primitivityIndex (krausChannel A hA)` are
bounded by `O(n^2)` (`conj:injectivityChannel`). -/
def QuantumChannelPrimitivityConjecture : Prop :=
  ∃ f : ℕ → ℕ, (fun n ↦ (f n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ 2) ∧
    ∀ (n g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g),
      IsPrimitiveChannel (krausChannel A hA) →
        HasEventuallyFullKrausRank (krausChannel A hA) ∧
          eventuallyFullKrausRankIndex (krausChannel A hA) ≤ f n ∧
          primitivityIndex (krausChannel A hA) ≤ f n

/-- A quantum channel `Φ` admits a zero-error `m`-step code if there exist two nonzero positive
semidefinite states `ρ₁, ρ₂` whose `m`-step outputs have orthogonal supports
`trace (Φ^m(ρ₁) * Φ^m(ρ₂)) = 0` (so `C_0^m(Φ) ≥ 1`). -/
def HasZeroErrorBlockCode {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n)) (m : ℕ) : Prop :=
  ∃ ρ₁ ρ₂ : Matrix (Fin n) (Fin n) ℂ,
    ρ₁.PosSemidef ∧ ρ₁ ≠ 0 ∧ ρ₂.PosSemidef ∧ ρ₂ ≠ 0 ∧
      ((CStarMatrix.ofMatrix.symm ((Φ^[m]) (CStarMatrix.ofMatrix ρ₁))) *
       (CStarMatrix.ofMatrix.symm ((Φ^[m]) (CStarMatrix.ofMatrix ρ₂)))).trace = 0

private lemma trace_re_pos_of_posSemidef_ne_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (hM0 : M ≠ 0) :
    0 < M.trace.re := by
  obtain ⟨i₀, hrow⟩ := Function.ne_iff.mp hM0
  obtain ⟨j₀, hij₀⟩ := Function.ne_iff.mp hrow
  have hdiag_pos : ∀ i : Fin n, 0 ≤ (M i i).re := fun i ↦
    (Complex.nonneg_iff.mp hM.diag_nonneg).1
  have hi0_pos : 0 < (M i₀ i₀).re := by
    by_contra hle
    have h0_ii : (M i₀ i₀).re = 0 := le_antisymm (not_lt.mp hle) (hdiag_pos i₀)
    have hii_eq0 : M i₀ i₀ = 0 :=
      Complex.ext h0_ii (Complex.nonneg_iff.mp hM.diag_nonneg).2.symm
    let denom : ℝ := (M j₀ j₀).re + 1
    have hdenom_pos : 0 < denom := by linarith [hdiag_pos j₀]
    let t : ℂ := -((M j₀ i₀) / (denom : ℂ))
    let v : Fin n → ℂ := fun i ↦ (if i = i₀ then 1 else 0) + t * (if i = j₀ then 1 else 0)
    have hquad := hM.re_dotProduct_nonneg v
    have hij_ne : i₀ ≠ j₀ := fun h ↦ hij₀ (by subst h; exact hii_eq0)
    have hji_eq : M j₀ i₀ = star (M i₀ j₀) := by
      have hc := congr_fun (congr_fun hM.1.eq j₀) i₀
      simpa [Matrix.conjTranspose_apply] using hc.symm
    have hv_eq : v = Pi.single i₀ (1 : ℂ) + Pi.single j₀ t := by
      ext i; simp [v, Pi.single_apply, eq_comm]
    have hquad_c : star v ⬝ᵥ (M *ᵥ v) =
        t * M i₀ j₀ + star (t * M i₀ j₀) + (star t * t) * M j₀ j₀ := by
      rw [hv_eq, Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp [Matrix.mulVec_single, hii_eq0, hji_eq, mul_comm, mul_left_comm, add_assoc]
    have hquad_val : RCLike.re (star v ⬝ᵥ (M *ᵥ v)) =
        -(Complex.normSq (M i₀ j₀) * (2 * denom - (M j₀ j₀).re) / denom ^ 2) := by
      rw [hquad_c]
      have hconj_mul : star (M i₀ j₀) * M i₀ j₀ = (Complex.normSq (M i₀ j₀) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      have ht_mul : (t * M i₀ j₀).re = -(Complex.normSq (M i₀ j₀) / denom) := by
        have htm : t * M i₀ j₀ = -((Complex.normSq (M i₀ j₀) : ℂ) / (denom : ℂ)) := by
          calc t * M i₀ j₀ = -((star (M i₀ j₀) * M i₀ j₀) / (denom : ℂ)) := by
                simp only [t, hji_eq, neg_mul, div_mul_eq_mul_div]
            _ = -((Complex.normSq (M i₀ j₀) : ℂ) / (denom : ℂ)) := by rw [hconj_mul]
        rw [htm, Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re]
      have ht_norm : ((star t * t) * M j₀ j₀).re =
          Complex.normSq (M i₀ j₀) * (M j₀ j₀).re / denom ^ 2 := by
        have hst : star t * t = ((Complex.normSq (M i₀ j₀) / denom ^ 2 : ℝ) : ℂ) := by
          have hst1 : star t * t = (M i₀ j₀ * star (M i₀ j₀)) / ((denom : ℂ) * (denom : ℂ)) := by
            simp only [t, hji_eq, star_neg, neg_mul_neg, RCLike.star_def, map_div₀,
              Complex.conj_ofReal, Complex.conj_conj, div_mul_div_comm]
          rw [hst1, RCLike.star_def, Complex.mul_conj, ← sq, Complex.ofReal_div, Complex.ofReal_pow]
        rw [hst, Complex.re_ofReal_mul]
        ring
      rw [RCLike.re_to_complex, Complex.add_re, Complex.add_re, ht_norm]
      simp only [RCLike.star_def, Complex.conj_re]
      rw [ht_mul]
      field_simp [ne_of_gt hdenom_pos]
      ring
    rw [hquad_val] at hquad
    have hnum_pos : 0 < Complex.normSq (M i₀ j₀) * (2 * denom - (M j₀ j₀).re) := by
      refine mul_pos (Complex.normSq_pos.mpr hij₀) ?_
      dsimp [denom]; linarith [hdiag_pos j₀]
    linarith [div_pos hnum_pos (sq_pos_of_pos hdenom_pos)]
  calc 0 < (M i₀ i₀).re := hi0_pos
    _ ≤ ∑ i : Fin n, (M i i).re :=
        Finset.single_le_sum (fun i _ ↦ hdiag_pos i) (Finset.mem_univ i₀)
    _ = M.trace.re := by simp [Matrix.trace]

private lemma iterate_posSemidef_ne_zero {n : ℕ} (Φ : QuantumChannel (Fin n) (Fin n))
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (k : ℕ) :
    (CStarMatrix.ofMatrix.symm ((Φ^[k]) (CStarMatrix.ofMatrix ρ))).PosSemidef ∧
      CStarMatrix.ofMatrix.symm ((Φ^[k]) (CStarMatrix.ofMatrix ρ)) ≠ 0 := by
  induction k with
  | zero => simpa using ⟨hρ, hρ0⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set σ := (Φ^[k]) (CStarMatrix.ofMatrix ρ)
    have hΦσ_nonneg : 0 ≤ Φ σ := Φ.map_nonneg (CStarMatrix.nonneg_iff_posSemidef.mpr ih.1)
    refine ⟨CStarMatrix.nonneg_iff_posSemidef.mp hΦσ_nonneg, ?_⟩
    intro h0
    have htr0 : CStarMatrix.trace (Φ σ) = 0 := by
      have hΦσ0 : Φ σ = 0 := CStarMatrix.ofMatrix.symm.injective h0
      simp [hΦσ0]
    rw [Φ.trace_map] at htr0
    have htr_pos := trace_re_pos_of_posSemidef_ne_zero ih.1 ih.2
    have htr0_re : (CStarMatrix.ofMatrix.symm σ).trace.re = 0 := by
      simpa [CStarMatrix.trace_def] using congrArg Complex.re htr0
    linarith

/-- **Zero-error capacity dichotomy (Sanz et al. 2010)**: Once `m` reaches the primitivity index
`q(Φ)` (with `q(Φ) ≤ m`), `Φ^m(ρ₁) > 0` for every nonzero `ρ₁ ≥ 0`, so `Φ` admits no zero-error
`m`-block code (`C_0^m(Φ) = 0`). -/
theorem not_hasZeroErrorBlockCode_of_primitivityIndex_le {n m : ℕ}
    {Φ : QuantumChannel (Fin n) (Fin n)} (hprim : IsPrimitiveChannel Φ)
    (hm : primitivityIndex Φ ≤ m) :
    ¬ HasZeroErrorBlockCode Φ m := by
  rintro ⟨ρ₁, ρ₂, hρ₁, hρ₁0, hρ₂, hρ₂0, horth⟩
  have hne : {l : ℕ | 1 ≤ l ∧ ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ ≠ 0 →
      (CStarMatrix.ofMatrix.symm ((Φ^[l]) (CStarMatrix.ofMatrix ρ))).PosDef}.Nonempty := hprim
  have hmem := Nat.sInf_mem hne
  set q := primitivityIndex Φ
  have hpos_m : (CStarMatrix.ofMatrix.symm ((Φ^[m]) (CStarMatrix.ofMatrix ρ₁))).PosDef := by
    have hm_split : m = q + (m - q) := (Nat.add_sub_of_le hm).symm
    rw [hm_split, Function.iterate_add_apply]
    obtain ⟨hpsd_sub, hne_sub⟩ := iterate_posSemidef_ne_zero Φ hρ₁ hρ₁0 (m - q)
    have hround : CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm ((Φ^[m - q]) (CStarMatrix.ofMatrix ρ₁))) =
        (Φ^[m - q]) (CStarMatrix.ofMatrix ρ₁) :=
      CStarMatrix.ofMatrix.apply_symm_apply _
    rw [← hround]
    exact hmem.2 _ hpsd_sub hne_sub
  set A := CStarMatrix.ofMatrix.symm ((Φ^[m]) (CStarMatrix.ofMatrix ρ₁))
  set B := CStarMatrix.ofMatrix.symm ((Φ^[m]) (CStarMatrix.ofMatrix ρ₂))
  obtain ⟨hB_psd, hB_ne0⟩ := iterate_posSemidef_ne_zero Φ hρ₂ hρ₂0 m
  let R : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt B
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  have hRmat : Rᴴ * R = B := by
    rw [hR_herm.eq]
    exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB_psd)
  have hR0 : R ≠ 0 := by
    intro h0; apply hB_ne0; change B = 0; rw [← hRmat, h0, Matrix.mul_zero]
  obtain ⟨i₀, hrow⟩ := Function.ne_iff.mp hR0
  obtain ⟨j₀, hij₀⟩ := Function.ne_iff.mp hrow
  let v : Fin n → ℂ := fun i ↦ star (R i₀ i)
  have hv : v ≠ 0 := fun h ↦ hij₀ (star_eq_zero.mp (congr_fun h j₀))
  have hv_pos : 0 < (star v ⬝ᵥ (A *ᵥ v)).re :=
    (Complex.lt_def.mp (hpos_m.dotProduct_mulVec_pos hv)).1
  have htr_ge : (star v ⬝ᵥ (A *ᵥ v)).re ≤ (A * B).trace.re := by
    rw [← hRmat, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hpsd_all : ∀ k : Fin n, 0 ≤ ((R * A * Rᴴ) k k).re := fun k ↦
      (Complex.nonneg_iff.mp
        (hpos_m.posSemidef.mul_mul_conjTranspose_same R).diag_nonneg).1
    have hk_eq : ((R * A * Rᴴ) i₀ i₀).re = (star v ⬝ᵥ (A *ᵥ v)).re := by
      have hc : (R * A * Rᴴ) i₀ i₀ = star v ⬝ᵥ (A *ᵥ v) := by
        simp only [v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, RCLike.star_def, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      exact congrArg Complex.re hc
    rw [← hk_eq]
    calc ((R * A * Rᴴ) i₀ i₀).re
        ≤ ∑ k : Fin n, ((R * A * Rᴴ) k k).re :=
          Finset.single_le_sum (fun k _ ↦ hpsd_all k) (Finset.mem_univ i₀)
      _ = (R * A * Rᴴ).trace.re := by simp [Matrix.trace]
      _ = (R * (A * Rᴴ)).trace.re := by rw [Matrix.mul_assoc]
  have horth_re : (A * B).trace.re = 0 := congrArg Complex.re horth
  linarith

/-- **Generic zero-error capacity dichotomy**: For `2 ≤ g` and `2 ≤ n`, with probability `1` under
`arvesonKrausMeasure g n hg`, a random Kraus tuple `A ∈ krausSet n g` induces a quantum channel
`krausChannel A hA` admitting no zero-error block code of length `2 * Nat.clog g n`. -/
theorem generic_quantum_channel_not_hasZeroErrorBlockCode {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n) :
    arvesonKrausMeasure g n (by omega)
      {A | ∃ hA : A ∈ krausSet n g,
        HasZeroErrorBlockCode (krausChannel A hA) (2 * Nat.clog g n)} = 0 := by
  have hsub : {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ∃ hA : A ∈ krausSet n g,
          HasZeroErrorBlockCode (krausChannel A hA) (2 * Nat.clog g n)} ⊆
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ∃ hA : A ∈ krausSet n g,
          ¬ IsPrimitiveChannel (krausChannel A hA) ∨
            ¬ (Real.logb g n ≤ (primitivityIndex (krausChannel A hA) : ℝ)) ∨
            2 * Nat.clog g n < primitivityIndex (krausChannel A hA)} := by
    rintro A ⟨hA, hcode⟩
    refine ⟨hA, ?_⟩
    by_contra hgood
    rw [not_or, not_or, not_not, not_not, not_lt] at hgood
    exact not_hasZeroErrorBlockCode_of_primitivityIndex_le hgood.1 hgood.2.2 hcode
  exact measure_mono_null hsub (generic_quantum_channel_primitivityIndex hg hn)

/-- Unconditional non-degenerate joint witness for `krausSet`, `IsPrimitiveChannel`,
`HasEventuallyFullKrausRank`, `eventuallyFullKrausRankIndex`, and `primitivityIndex`
for every `2 ≤ n`. -/
theorem exists_primitive_krausChannel_nondegenerate {n : ℕ} (hn : 2 ≤ n) :
    ∃ (g : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ krausSet n g),
      2 ≤ g ∧ IsPrimitiveChannel (krausChannel A hA) ∧
        HasEventuallyFullKrausRank (krausChannel A hA) ∧
        eventuallyFullKrausRankIndex (krausChannel A hA) = 1 ∧
        primitivityIndex (krausChannel A hA) = 1 := by
  classical
  let g := n * n
  let e : Fin g ≃ Fin n × Fin n := (Fintype.equivFinOfCardEq (by simp [g])).symm
  let c : ℂ := ((1 / Real.sqrt n : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    have hsqrt : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero hsqrt.ne')
  let A : Fin g → Matrix (Fin n) (Fin n) ℂ := fun k ↦ c • Matrix.single (e k).1 (e k).2 1
  have hA : A ∈ krausSet n g := by
    rw [mem_krausSet_iff]
    let term : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ := fun ij ↦
      (c • Matrix.single ij.1 ij.2 (1 : ℂ))ᴴ * (c • Matrix.single ij.1 ij.2 (1 : ℂ))
    change (∑ k : Fin g, term (e k)) = 1
    rw [Equiv.sum_comp e term]
    have hterm : ∀ ij : Fin n × Fin n,
        term ij = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) • Matrix.single ij.2 ij.2 (1 : ℂ) := by
      rintro ⟨i, j⟩
      dsimp only [term]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hconj : star c * c = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
        have hre : (1 / Real.sqrt n) * (1 / Real.sqrt n) = (1 : ℝ) / (n : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n))]
        dsimp only [c]
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hre]
      have hsingle : (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j (1 : ℂ) =
          Matrix.single j j (1 : ℂ) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
          RCLike.star_def]
        rw [Finset.sum_eq_single i]
        · by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hconj, hsingle]
    simp_rw [hterm, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin n,
        (∑ _i : Fin n, (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) • Matrix.single j j (1 : ℂ)) =
          Matrix.single j j (1 : ℂ) := by
      intro j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hcoeff : ((n : ℂ) * (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) = 1 := by
        push_cast; exact mul_one_div_cancel hn_ne
      rw [hcoeff, one_smul]
    rw [Finset.sum_comm]
    simp_rw [hinner]
    ext a b
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hab
      · rfl
  have htop1 : wordSpan A 1 = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro M
    have hdecomp : M = ∑ i : Fin n, ∑ j : Fin n,
        M i j • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia]) (by simp),
        Finset.sum_eq_single b (fun j _ hjb ↦ by simp [Ne.symm hjb]) (by simp)]
      simp
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ ?_
    have hsingle : Matrix.vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) =
        c⁻¹ • A (e.symm (i, j)) := by
      ext a b
      simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.single_apply,
        Pi.single_apply, Equiv.apply_symm_apply]
      by_cases h1 : a = i <;> by_cases h2 : b = j
      · subst h1 h2; simp [hc_ne]
      · have h2' : j ≠ b := fun h ↦ h2 h.symm
        simp [h2, h2']
      · have h1' : i ≠ a := fun h ↦ h1 h.symm
        simp [h1, h1']
      · have h1' : i ≠ a := fun h ↦ h1 h.symm
        simp [h1, h1', h2]
    have hword : wordProd A (fun _ : Fin 1 ↦ e.symm (i, j)) = A (e.symm (i, j)) := by
      rw [wordProd_succ, wordProd_zero, mul_one]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (hword ▸ wordProd_mem_wordSpan A _)
  have hwie : IsWieGeneratingSystem A := ⟨1, htop1⟩
  have hwie_pos : 1 ≤ wieLength A := by
    by_contra h0
    have hw0 : wieLength A = 0 := by omega
    have htop0 : wordSpan A 0 = ⊤ := hw0 ▸ wordSpan_wieLength_eq_top hwie
    have hfin := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦
      Module.finrank ℂ S) htop0
    rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hfin
    have h0' : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
      rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
    nlinarith
  have hwie_eq : wieLength A = 1 :=
    le_antisymm (wieLength_le_of_wordSpan_eq_top htop1) hwie_pos
  have hfull : HasEventuallyFullKrausRank (krausChannel A hA) :=
    (hasEventuallyFullKrausRank_krausChannel_iff_isWieGeneratingSystem A hA).mpr hwie
  have hfull_idx : eventuallyFullKrausRankIndex (krausChannel A hA) = 1 := by
    rw [eventuallyFullKrausRankIndex_krausChannel_eq_wieLength A hA, hwie_eq]
  obtain ⟨hprim, hprim_le⟩ := primitivityIndex_le_wieLength hn hA hwie
  obtain ⟨q, hq1, hq_posdef⟩ := hprim
  have hprim_pos : 1 ≤ primitivityIndex (krausChannel A hA) :=
    (Nat.sInf_mem (⟨q, hq1, hq_posdef⟩ : {l : ℕ | 1 ≤ l ∧ ∀ ρ : Matrix (Fin n) (Fin n) ℂ,
      ρ.PosSemidef → ρ ≠ 0 →
      (CStarMatrix.ofMatrix.symm
        (((krausChannel A hA)^[l]) (CStarMatrix.ofMatrix ρ))).PosDef}.Nonempty)).1
  have hprim_eq : primitivityIndex (krausChannel A hA) = 1 := by omega
  exact ⟨g, A, hA, show 2 ≤ n * n by nlinarith, ⟨q, hq1, hq_posdef⟩, hfull, hfull_idx, hprim_eq⟩

end ArvesonMeasureAndCorollary4

end Papers.arxiv_2301_08241
