module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Natalie Parham,
   Francisca Vasconcelos, Henry Yuen, "On the Pauli Spectrum of QAC0", arXiv:2311.09631,
   https://arxiv.org/abs/2311.09631, DOI: https://doi.org/10.1145/3618260.3649662. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09631.Choi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary-State Postselection and Linear Combinations of Channels

This module formalizes Section 3.2 and Appendix A of *On the Pauli Spectrum of QAC0*
(`arXiv:2311.09631`):
- `auxChannel`: fixing the last `a` input qubits of an `(n + a)`-to-`l`-qubit channel to an
  `a`-qubit density matrix `ψ`.
- `choiRep_aux_collapse_pauliCoeff` (Proposition 26).
- `pauliWeightGt_aux_le` (Proposition 27),
  `pauliWeightGt_clean_aux_le` (Proposition 25), and `pauliWeightGt_dirty_aux_le`.
- Appendix A (Lemma 39): `pauliWeightGt_linearComb_le`,
  `pauliWeightGt_linearComb_abs_le`, and signed-weight counterexample
  `pauliWeightGt_linearComb_signed_counterexample`.

## Main definitions

* `Papers.arxiv_2311_09631.auxChannel`: channel obtained by fixing `a` auxiliary input qubits.
* `Papers.arxiv_2311_09631.cleanState`, `Papers.arxiv_2311_09631.dirtyState`:
  `|0^a⟩⟨0^a|` and `2^{-a} I_{2^a}`.

## Main results

* `Papers.arxiv_2311_09631.choiRep_aux_collapse_pauliCoeff`: Proposition 26.
* `Papers.arxiv_2311_09631.pauliWeightGt_aux_le`: Proposition 27.
* `Papers.arxiv_2311_09631.pauliWeightGt_clean_aux_le`: Proposition 25.
* `Papers.arxiv_2311_09631.pauliWeightGt_linearComb_le`: Appendix A, Lemma 39 (nonnegative weights).
* `Papers.arxiv_2311_09631.pauliWeightGt_linearComb_signed_counterexample`: signed witness.
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Section 3.2: Postselecting auxiliary states -/

/-- The `n`-to-`l`-qubit channel `E'(ρ) = E(ρ ⊗ ψ)` obtained by fixing the last `a` input qubits
of an `(n + a)`-to-`l`-qubit channel `E` to an `a`-qubit density matrix `ψ`. -/
noncomputable def auxChannel {n a l : ℕ} (E : QuantumChannel (n + a) l)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ) :
    QuantumChannel n l :=
  QuantumChannel.ofCPTP
    { toFun := fun ρ => E (qubitKron ρ ψ)
      map_add' := fun ρ₁ ρ₂ => by
        rw [qubitKron_add_left, map_add]
      map_smul' := fun c ρ => by
        rw [qubitKron_smul_left, map_smul, RingHom.id_apply] }
    (by
      intro κ _ _ ρ hρ
      let e : κ × (Fin (n + a) → Bool) ≃ (κ × (Fin n → Bool)) × (Fin a → Bool) :=
        (Equiv.prodCongr (Equiv.refl κ) (finAddEquiv n a)).trans (Equiv.prodAssoc _ _ _).symm
      have hρψ : ((ρ ⊗ₖ ψ).submatrix e e).PosSemidef :=
        (hρ.kronecker hψ.posSemidef).submatrix e
      have hCP := E.isCompletelyPositive κ ((ρ ⊗ₖ ψ).submatrix e e) hρψ
      have heq : tensorIdApply κ
          { toFun := fun σ => E (qubitKron σ ψ)
            map_add' := fun σ₁ σ₂ => by
              rw [qubitKron_add_left, map_add]
            map_smul' := fun c σ => by
              rw [qubitKron_smul_left, map_smul, RingHom.id_apply] } ρ =
          tensorIdApply κ E.toLinearMap ((ρ ⊗ₖ ψ).submatrix e e) := by
        ext p q
        simp only [tensorIdApply_apply, LinearMap.coe_mk, AddHom.coe_mk]
        refine congrFun (congrFun (congrArg E.toLinearMap ?_) p.2) q.2
        ext z w
        exact (qubitKron_apply (Matrix.of fun x y => ρ (p.1, x) (q.1, y)) ψ z w).trans
          (by simp [e])
      rw [heq]
      exact hCP)
    (fun ρ => by
      simp [E.trace_preserving, trace_qubitKron, hψ.trace_eq_one])

theorem auxChannel_apply {n a l : ℕ} (E : QuantumChannel (n + a) l)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    auxChannel E hψ ρ = E (qubitKron ρ ψ) := by
  unfold auxChannel
  exact QuantumChannel.ofCPTP_apply _ _ _ ρ

/-- Equivalence reordering `(n + a) + l` qubits into `(n + l) + a` qubits (putting the `a`
auxiliary qubits last). -/
noncomputable def auxLastEquiv (n a l : ℕ) :
    (Fin (n + l + a) → Bool) ≃ (Fin (n + a + l) → Bool) :=
  (finAddEquiv (n + l) a).trans
    (((Equiv.prodCongr (finAddEquiv n l) (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr (finAddEquiv n a).symm (Equiv.refl _)).trans
          (finAddEquiv (n + a) l).symm)))

/-- **Proposition 26**:
`Φ_{E'} = Tr_aux(Φ_E (I_in ⊗ ψᵀ_aux ⊗ I_out))`, expressed cleanly on Pauli coefficients:
`Φ̂_{E'}(P) = ∑_{Q ∈ P_a} Φ̂_E(P ⊗_aux Q) Tr(Q ψᵀ)`. -/
theorem choiRep_aux_collapse_pauliCoeff {n a l : ℕ} (E : QuantumChannel (n + a) l)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (P : PauliString (n + l)) :
    pauliCoeff (choiRep (auxChannel E hψ)) P =
      ∑ Q : PauliString a,
        pauliCoeff (choiRep E)
          (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2) *
          (Q.toMatrix * ψᵀ).trace := by
  set P_in := (pauliAddEquiv n l P).1
  set P_out := (pauliAddEquiv n l P).2
  have hP : P = pauliConcat P_in P_out := by
    rw [← pauliAddEquiv_symm_apply]
    exact ((pauliAddEquiv n l).symm_apply_apply P).symm
  have hψT :
      ψᵀ = ∑ Q : PauliString a, (((2 : ℂ) ^ a)⁻¹ * (Q.toMatrix * ψᵀ).trace) • Q.toMatrix := by
    have := pauli_expansion ψᵀ
    simpa only [pauliCoeff_eq_trace] using this
  rw [pauliCoeff_eq_trace, hP]
  have htr : ((pauliConcat P_in P_out).toMatrix * choiRep (auxChannel E hψ)).trace =
      ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
        P_in.toMatrix x x' * (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) ψ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← qubitKron_pauliString,
      qubitKron_apply, choiRep_apply, auxChannel_apply]
    rw [← (finAddEquiv n l).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y
      rw [← (finAddEquiv n l).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  rw [htr]
  have hψ_exp : ψ = ∑ Q : PauliString a,
      (((2 : ℂ) ^ a)⁻¹ * (Q.toMatrix * ψᵀ).trace) • Q.toMatrixᵀ := by
    have h := congrArg Matrix.transpose hψT
    simpa [Matrix.transpose_sum, Matrix.transpose_smul] using h
  have hQ_trace : ∀ Q : PauliString a,
      ((2 : ℂ) ^ (n + l))⁻¹ *
        ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
          P_in.toMatrix x x' *
            (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) Q.toMatrixᵀ)).trace =
      (2 : ℂ) ^ a * pauliCoeff (choiRep E) (pauliConcat (pauliConcat P_in Q) P_out) := by
    intro Q
    rw [pauliCoeff_eq_trace]
    have hE_tr :
        ((pauliConcat (pauliConcat P_in Q) P_out).toMatrix * choiRep E).trace =
        ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
          P_in.toMatrix x x' *
            (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) Q.toMatrixᵀ)).trace := by
      have hsingle : ∀ x' x : Fin n → Bool,
          qubitKron (Matrix.single x' x (1 : ℂ)) Q.toMatrixᵀ =
          ∑ u : Fin a → Bool, ∑ u' : Fin a → Bool,
            Q.toMatrix u u' • Matrix.single ((finAddEquiv n a).symm (x', u'))
              ((finAddEquiv n a).symm (x, u)) 1 := by
        intro x' x
        ext z w
        simp only [qubitKron_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.single_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single (finAddEquiv n a w).2
          (fun u _ hu => Finset.sum_eq_zero fun u' _ => by
            have hne : (finAddEquiv n a).symm (x, u) ≠ w := fun hw =>
              hu (by rw [← hw, Equiv.apply_symm_apply])
            simp [hne])
          (by simp)]
        rw [Finset.sum_eq_single (finAddEquiv n a z).2
          (fun u' _ hu' => by
            have hne : (finAddEquiv n a).symm (x', u') ≠ z := fun hz =>
              hu' (by rw [← hz, Equiv.apply_symm_apply])
            simp [hne])
          (by simp)]
        have hz : (finAddEquiv n a).symm (x', (finAddEquiv n a z).2) = z ↔
            x' = (finAddEquiv n a z).1 := by
          constructor
          · intro h; rw [← h, Equiv.apply_symm_apply]
          · intro h
            apply (finAddEquiv n a).injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext h rfl
        have hw : (finAddEquiv n a).symm (x, (finAddEquiv n a w).2) = w ↔
            x = (finAddEquiv n a w).1 := by
          constructor
          · intro h; rw [← h, Equiv.apply_symm_apply]
          · intro h
            apply (finAddEquiv n a).injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext h rfl
        simp only [hz, hw]
        by_cases h1 : x' = (finAddEquiv n a z).1 <;>
          by_cases h2 : x = (finAddEquiv n a w).1 <;>
          simp [h1, h2]
      have hrewrite :
          (∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
            P_in.toMatrix x x' *
              (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) Q.toMatrixᵀ)).trace) =
          ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool, ∑ u : Fin a → Bool, ∑ u' : Fin a → Bool,
            ∑ y : Fin l → Bool, ∑ y' : Fin l → Bool,
              P_in.toMatrix x x' * (Q.toMatrix u u' *
                (P_out.toMatrix y y' *
                  E (Matrix.single ((finAddEquiv n a).symm (x', u'))
                    ((finAddEquiv n a).symm (x, u)) 1) y' y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [hsingle x' x]
        simp only [map_sum, map_smul, Matrix.mul_smul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      rw [hrewrite]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← qubitKron_pauliString,
        qubitKron_apply, choiRep_apply]
      rw [← (finAddEquiv (n + a) l).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      rw [← (finAddEquiv n a).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      conv_lhs =>
        arg 2; ext x; arg 2; ext u; arg 2; ext y
        rw [← (finAddEquiv (n + a) l).symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        rw [← (finAddEquiv n a).symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
      have hpull {α₁ α₂ α₃ β₁ β₂ β₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃]
          [Fintype β₁] [Fintype β₂] [Fintype β₃] (f : α₁ → α₂ → α₃ → β₁ → β₂ → β₃ → ℂ) :
          (∑ x, ∑ u, ∑ y, ∑ x', ∑ u', ∑ y', f x u y x' u' y') =
          ∑ x, ∑ x', ∑ u, ∑ u', ∑ y, ∑ y', f x u y x' u' y' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
      exact (hpull fun (x : Fin n → Bool) (u : Fin a → Bool) (y : Fin l → Bool)
          (x' : Fin n → Bool) (u' : Fin a → Bool) (y' : Fin l → Bool) =>
        P_in.toMatrix x x' * Q.toMatrix u u' * P_out.toMatrix y y' *
          E (Matrix.single ((finAddEquiv n a).symm (x', u'))
            ((finAddEquiv n a).symm (x, u)) 1) y' y).trans
        (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring)
    rw [hE_tr, show n + a + l = (n + l) + a by omega, pow_add (2 : ℂ) (n + l) a, mul_inv]
    have h2a : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    field_simp [h2a]
  have hsub :
      ((2 : ℂ) ^ (n + l))⁻¹ *
        (∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
          P_in.toMatrix x x' * (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) ψ)).trace) =
      ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool, ∑ Q : PauliString a,
        ((2 : ℂ) ^ (n + l))⁻¹ *
          (P_in.toMatrix x x' *
            (((2 : ℂ) ^ a)⁻¹ * (Q.toMatrix * ψᵀ).trace *
              (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) Q.toMatrixᵀ)).trace)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    conv_lhs => rw [hψ_exp, qubitKron_sum_right]
    simp only [qubitKron_smul_right, map_sum, map_smul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  rw [hsub]
  have hswapQ :
      (∑ x : Fin n → Bool, ∑ x' : Fin n → Bool, ∑ Q : PauliString a,
        ((2 : ℂ) ^ (n + l))⁻¹ *
          (P_in.toMatrix x x' *
            (((2 : ℂ) ^ a)⁻¹ * (Q.toMatrix * ψᵀ).trace *
              (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) Q.toMatrixᵀ)).trace))) =
      ∑ Q : PauliString a,
        (((2 : ℂ) ^ a)⁻¹ * (Q.toMatrix * ψᵀ).trace) *
          (((2 : ℂ) ^ (n + l))⁻¹ *
            ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
              P_in.toMatrix x x' *
                (P_out.toMatrix * E (qubitKron (Matrix.single x' x 1) Q.toMatrixᵀ)).trace) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  rw [hswapQ]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [hQ_trace Q]
  have h2a : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  field_simp [h2a]

/-- **Proposition 27**: fixing `a` auxiliary input qubits of
an `(n + a)`-to-`l`-qubit channel `E` to a state `ψ` multiplies the Pauli weight above degree `k`
by at most `2^a ‖ψ‖_F²`:
`W^{>k}[Φ_{E'}] ≤ 2^a ‖ψ‖_F² W^{>k}[Φ_E]`. -/
theorem pauliWeightGt_aux_le {n a l : ℕ} (E : QuantumChannel (n + a) l)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ) (k : ℕ) :
    pauliWeightGt k (choiRep (auxChannel E hψ)) ≤
      (2 : ℝ) ^ a * frobeniusNormSq ψ * pauliWeightGt k (choiRep E) := by
  have hpt (P : PauliString (n + l)) :
      ‖pauliCoeff (choiRep (auxChannel E hψ)) P‖ ^ 2 ≤
        (∑ Q : PauliString a,
          ‖pauliCoeff (choiRep E)
            (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2)‖ ^ 2) *
        (∑ Q : PauliString a, ‖(Q.toMatrix * ψᵀ).trace‖ ^ 2) := by
    rw [choiRep_aux_collapse_pauliCoeff]
    have htri := norm_sum_le (Finset.univ : Finset (PauliString a))
      (fun Q => pauliCoeff (choiRep E)
        (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2) *
        (Q.toMatrix * ψᵀ).trace)
    simp only [norm_mul] at htri
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (PauliString a))
      (fun Q => ‖pauliCoeff (choiRep E)
        (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2)‖)
      (fun Q => ‖(Q.toMatrix * ψᵀ).trace‖)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans hcs) 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq
  have hsum_le :
      (∑ P : PauliString (n + l) with k < P.degree,
        ‖pauliCoeff (choiRep (auxChannel E hψ)) P‖ ^ 2) ≤
      (∑ P : PauliString (n + l) with k < P.degree, ∑ Q : PauliString a,
        ‖pauliCoeff (choiRep E)
          (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2)‖ ^ 2) *
        (∑ Q : PauliString a, ‖(Q.toMatrix * ψᵀ).trace‖ ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun P _ => hpt P
  have hparseval :
      ∑ Q : PauliString a, ‖(Q.toMatrix * ψᵀ).trace‖ ^ 2 = (2 : ℝ) ^ a * frobeniusNormSq ψ := by
    have h1 : ∀ Q : PauliString a, ‖(Q.toMatrix * ψᵀ).trace‖ ^ 2 =
        ((2 : ℝ) ^ a) ^ 2 * ‖pauliCoeff ψᵀ Q‖ ^ 2 := by
      intro Q
      rw [pauliCoeff_eq_trace, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow,
        inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp_rw [h1, ← Finset.mul_sum, ← pauli_parseval, frobeniusNormSq_transpose]
    field_simp
  have hfirst :
      (∑ P : PauliString (n + l) with k < P.degree, ∑ Q : PauliString a,
        ‖pauliCoeff (choiRep E)
          (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2)‖ ^ 2) ≤
      ∑ R : PauliString (n + a + l) with k < R.degree, ‖pauliCoeff (choiRep E) R‖ ^ 2 := by
    let emb : PauliString (n + l) × PauliString a ↪ PauliString (n + a + l) :=
      ⟨fun p =>
          pauliConcat (pauliConcat (pauliAddEquiv n l p.1).1 p.2) (pauliAddEquiv n l p.1).2,
        fun p q h => by
          have h1 : (pauliAddEquiv (n + a) l (pauliConcat
              (pauliConcat (pauliAddEquiv n l p.1).1 p.2) (pauliAddEquiv n l p.1).2)) =
            (pauliAddEquiv (n + a) l (pauliConcat
              (pauliConcat (pauliAddEquiv n l q.1).1 q.2) (pauliAddEquiv n l q.1).2)) :=
            congrArg _ h
          simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
          have h2 := congrArg (pauliAddEquiv n a) h1.1
          simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h2
          ext1
          · apply (pauliAddEquiv n l).injective
            exact Prod.ext h2.1 h1.2
          · exact h2.2⟩
    rw [← Finset.sum_product']
    have hsub : ((Finset.univ.filter fun P : PauliString (n + l) => k < P.degree) ×ˢ
        (Finset.univ : Finset (PauliString a))).map emb ⊆
        Finset.univ.filter fun R : PauliString (n + a + l) => k < R.degree := by
      intro R hR
      simp only [Finset.mem_map, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hR ⊢
      obtain ⟨⟨P, Q⟩, hP, rfl⟩ := hR
      have hdegP :
          P.degree = (pauliAddEquiv n l P).1.degree + (pauliAddEquiv n l P).2.degree := by
        have hPeq : P = pauliConcat (pauliAddEquiv n l P).1 (pauliAddEquiv n l P).2 := by
          rw [← pauliAddEquiv_symm_apply]
          exact ((pauliAddEquiv n l).symm_apply_apply P).symm
        conv_lhs => rw [hPeq]
        rw [pauliConcat_degree]
      change k <
        (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2).degree
      rw [pauliConcat_degree, pauliConcat_degree]
      dsimp only at hP
      omega
    change (∑ x ∈ (Finset.univ.filter fun P : PauliString (n + l) => k < P.degree) ×ˢ
        (Finset.univ : Finset (PauliString a)), ‖pauliCoeff (choiRep E) (emb x)‖ ^ 2) ≤ _
    rw [← Finset.sum_map _ emb (fun R => ‖pauliCoeff (choiRep E) R‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [hparseval] at hsum_le
  rw [pauliWeightGt_eq_sum, pauliWeightGt_eq_sum]
  calc ∑ P : PauliString (n + l) with k < P.degree,
          ‖pauliCoeff (choiRep (auxChannel E hψ)) P‖ ^ 2
      ≤ (∑ P : PauliString (n + l) with k < P.degree, ∑ Q : PauliString a,
          ‖pauliCoeff (choiRep E)
            (pauliConcat (pauliConcat (pauliAddEquiv n l P).1 Q) (pauliAddEquiv n l P).2)‖ ^ 2) *
          ((2 : ℝ) ^ a * frobeniusNormSq ψ) := hsum_le
    _ ≤ (∑ R : PauliString (n + a + l) with k < R.degree, ‖pauliCoeff (choiRep E) R‖ ^ 2) *
          ((2 : ℝ) ^ a * frobeniusNormSq ψ) :=
        mul_le_mul_of_nonneg_right hfirst
          (mul_nonneg (by positivity) (frobeniusNormSq_nonneg ψ))
    _ = (2 : ℝ) ^ a * frobeniusNormSq ψ *
          ∑ R : PauliString (n + a + l) with k < R.degree, ‖pauliCoeff (choiRep E) R‖ ^ 2 :=
        mul_comm _ _

/-- The `a`-qubit clean state `|0^a⟩⟨0^a|`. -/
def cleanState (a : ℕ) : Matrix (Fin a → Bool) (Fin a → Bool) ℂ :=
  Matrix.single (fun _ => false) (fun _ => false) 1

theorem cleanState_eq (a : ℕ) :
    cleanState a = Matrix.single (fun _ => false) (fun _ => false) 1 := by
  rfl

theorem isDensityMatrix_cleanState (a : ℕ) :
    Cslib.Quantum.IsDensityMatrix (cleanState a) := by
  refine ⟨?_, ?_⟩
  · have h : cleanState a = Matrix.vecMulVec (fun x => if x = fun _ => false then 1 else 0)
        (star fun x => if x = fun _ => false then 1 else 0) := by
      ext x y
      simp only [cleanState, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false <;>
        simp [hx, hy, eq_comm]
    rw [h]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · simp [cleanState]

theorem frobeniusNormSq_cleanState (a : ℕ) : frobeniusNormSq (cleanState a) = 1 := by
  rw [frobeniusNormSq_eq_sum]
  simp only [cleanState, Matrix.single_apply]
  rw [Finset.sum_eq_single (fun _ => false)
    (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single (fun _ => false)
    (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

/-- The `a`-qubit maximally mixed ("dirty") state `2^{-a} I_{2^a}`. -/
noncomputable def dirtyState (a : ℕ) : Matrix (Fin a → Bool) (Fin a → Bool) ℂ :=
  ((2 : ℂ) ^ a)⁻¹ • 1

theorem dirtyState_eq (a : ℕ) :
    dirtyState a = ((2 : ℂ) ^ a)⁻¹ • 1 := by
  rfl

theorem isDensityMatrix_dirtyState (a : ℕ) :
    Cslib.Quantum.IsDensityMatrix (dirtyState a) := by
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℂ) ≤ ((2 : ℂ) ^ a)⁻¹ := by
      have heq : ((2 : ℂ) ^ a)⁻¹ = ((((2 : ℝ) ^ a)⁻¹ : ℝ) : ℂ) := by
        simp [Complex.ofReal_inv, Complex.ofReal_pow]
      rw [heq, Complex.le_def]
      simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
      exact ⟨by positivity, trivial⟩
    exact Matrix.PosSemidef.one.smul hpos
  · rw [dirtyState, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (pow_ne_zero a (by norm_num))]

theorem frobeniusNormSq_dirtyState (a : ℕ) :
    frobeniusNormSq (dirtyState a) = ((2 : ℝ) ^ a)⁻¹ := by
  rw [dirtyState, frobeniusNormSq_smul, frobeniusNormSq_one, norm_inv, norm_pow,
    Complex.norm_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

/-- **Proposition 25**: clean auxiliary qubits blow up high-degree
Pauli weight by at most `2^a`. -/
theorem pauliWeightGt_clean_aux_le {n a l : ℕ} (E : QuantumChannel (n + a) l) (k : ℕ) :
    pauliWeightGt k (choiRep (auxChannel E (isDensityMatrix_cleanState a))) ≤
      (2 : ℝ) ^ a * pauliWeightGt k (choiRep E) := by
  simpa [frobeniusNormSq_cleanState] using pauliWeightGt_aux_le E (isDensityMatrix_cleanState a) k

/-- **Dirty auxiliary qubits**: maximally mixed auxiliary qubits do not
increase high-degree Pauli weight at all. -/
theorem pauliWeightGt_dirty_aux_le {n a l : ℕ} (E : QuantumChannel (n + a) l) (k : ℕ) :
    pauliWeightGt k (choiRep (auxChannel E (isDensityMatrix_dirtyState a))) ≤
      pauliWeightGt k (choiRep E) := by
  have h := pauliWeightGt_aux_le E (isDensityMatrix_dirtyState a) k
  rw [frobeniusNormSq_dirtyState, mul_inv_cancel₀ (by positivity), one_mul] at h
  exact h

/-! ### Appendix A: Linear combinations of channels -/

/-- **Appendix A, Lemma 39 (general signed-weight version)**: for any linear combination
`E = ∑_i α_i E_i` of channels with `W^{>k}[Φ_{E_i}] ≤ ε`, we have
`W^{>k}[Φ_E] ≤ (∑_i |α_i|)² ε`. -/
theorem pauliWeightGt_linearComb_abs_le {n l : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (E : ι → QuantumChannel n l) {k : ℕ} {ε : ℝ}
    (hE : ∀ i, pauliWeightGt k (choiRep (E i)) ≤ ε) :
    pauliWeightGt k (∑ i : ι, (α i : ℂ) • choiRep (E i)) ≤ (∑ i : ι, |α i|) ^ 2 * ε := by
  by_cases hne : Nonempty ι
  · have hε : 0 ≤ ε := (pauliWeightGt_nonneg k _).trans (hE hne.some)
    have hsqrt : Real.sqrt (pauliWeightGt k (∑ i : ι, (α i : ℂ) • choiRep (E i))) ≤
        ∑ i : ι, |α i| * Real.sqrt ε := by
      have hsum : ∀ s : Finset ι,
          Real.sqrt (pauliWeightGt k (∑ i ∈ s, (α i : ℂ) • choiRep (E i))) ≤
            ∑ i ∈ s, |α i| * Real.sqrt (pauliWeightGt k (choiRep (E i))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [pauliWeightGt_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          refine (sqrt_pauliWeightGt_add_le k _ _).trans (add_le_add ?_ ih)
          rw [pauliWeightGt_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
            Complex.norm_real, Real.norm_eq_abs]
      refine (hsum Finset.univ).trans (Finset.sum_le_sum fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE i)) (abs_nonneg _)
    rw [← Finset.sum_mul] at hsqrt
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rw [Real.sq_sqrt (pauliWeightGt_nonneg k _), mul_pow, Real.sq_sqrt hε] at hsq
    exact hsq
  · have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    simp [hempty, pauliWeightGt_zero]

/-- **Appendix A, Lemma 39**: for a nonnegative linear combination
`E = ∑_i α_i E_i` (`α_i ≥ 0`) with `W^{>k}[Φ_{E_i}] ≤ ε`, we have
`W^{>k}[Φ_E] ≤ (∑_i α_i)² ε`. -/
theorem pauliWeightGt_linearComb_le {n l : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (E : ι → QuantumChannel n l) {k : ℕ} {ε : ℝ}
    (hE : ∀ i, pauliWeightGt k (choiRep (E i)) ≤ ε) :
    pauliWeightGt k (∑ i : ι, (α i : ℂ) • choiRep (E i)) ≤ (∑ i : ι, α i) ^ 2 * ε := by
  have h := pauliWeightGt_linearComb_abs_le α E hE
  have habs : ∑ i : ι, |α i| = ∑ i : ι, α i :=
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (hα i)
  rwa [habs] at h

/-- **Formalization note witness (Appendix A, Lemma 39)**: without `α_i ≥ 0`, the literal bound
`W^{>k}[∑_i α_i Φ_{E_i}] ≤ (∑_i α_i)² ε` fails for signed weights `α = (1, -1)` (where
`∑_i α_i = 0`), taking `E₀ = id` (`1`-to-`1` qubit) and `E₁ = const |0⟩⟨0|`. -/
theorem pauliWeightGt_linearComb_signed_counterexample :
    let E₀ : QuantumChannel 1 1 :=
      unitaryChannelNoAux (n := 1) (by omega) 1
    let E₁ : QuantumChannel 1 1 :=
      QuantumChannel.ofCPTP
        { toFun := fun ρ => ρ.trace • cleanState 1
          map_add' := fun A B => by simp [Matrix.trace_add, add_smul]
          map_smul' := fun c A => by simp [Matrix.trace_smul, mul_smul] }
        (by
          intro κ _ _ ρ hρ
          have heq : tensorIdApply κ
              { toFun := fun σ => σ.trace • cleanState 1
                map_add' := fun A B => by simp [Matrix.trace_add, add_smul]
                map_smul' := fun c A => by simp [Matrix.trace_smul, mul_smul] } ρ =
              Cslib.Quantum.partialTraceRight (ρ.submatrix
                (Equiv.refl _) (Equiv.refl _)) ⊗ₖ cleanState 1 := by
            ext p q
            simp [tensorIdApply_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.trace,
              Matrix.diag_apply, Finset.sum_mul]
          rw [heq]
          exact (Cslib.Quantum.posSemidef_partialTraceRight hρ).kronecker
            (isDensityMatrix_cleanState 1).posSemidef)
        (fun ρ => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul,
            (isDensityMatrix_cleanState 1).trace_eq_one, smul_eq_mul, mul_one])
    let α : Fin 2 → ℝ := ![1, -1]
    let Es : Fin 2 → QuantumChannel 1 1 := ![E₀, E₁]
    (∑ i : Fin 2, α i) ^ 2 * 1 <
      pauliWeightGt 1 (∑ i : Fin 2, (α i : ℂ) • choiRep (Es i)) := by
  intro E₀ E₁ α Es
  have hsum : (∑ i : Fin 2, α i) = 0 := by simp [α, Fin.sum_univ_two]
  rw [hsum, zero_pow (by norm_num), zero_mul]
  let Pzz : PauliString 2 := fun _ => .Z
  have hdeg : 1 < Pzz.degree := by
    have hcard : Pzz.degree = 2 := by
      rw [PauliString.degree_eq_card_supp]
      have hsupp : Pzz.supp = Finset.univ := by
        ext i; simp [PauliString.mem_supp_iff, Pzz]
      rw [hsupp]; simp
    omega
  have hpos : 0 < ‖pauliCoeff (∑ i : Fin 2, (α i : ℂ) • choiRep (Es i)) Pzz‖ ^ 2 := by
    have hcoeff : pauliCoeff (∑ i : Fin 2, (α i : ℂ) • choiRep (Es i)) Pzz ≠ 0 := by
      have h0 : pauliCoeff (choiRep E₀) Pzz = 1 / 2 := by
        rw [pauliCoeff_eq_trace]
        have hE0_eq : choiRep E₀ = rho0Matrix 1 (by omega) := by
          have halt := unitaryChoiRep_altdef (n := 1) (by omega) 1
          have h11 : qubitKron (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := qubitKron_one
          simpa [E₀, unitaryChoiRepNoAux_eq_choiRep, Matrix.transpose_one, Matrix.conjTranspose_one,
            h11] using halt
        have htr : (Pzz.toMatrix * choiRep E₀).trace = 2 := by
          rw [hE0_eq, Matrix.trace]
          simp only [Matrix.diag_apply, Matrix.mul_apply, PauliString.toMatrix_apply,
            Pzz, SinglePauli.toMatrix_Z, Cslib.Quantum.pauliZ_apply, rho0Matrix_apply,
            qubitKron_apply, epr1Proj_apply, Matrix.one_apply]
          have hterm (z : Fin 2 → Bool) :
              (∑ w : Fin 2 → Bool,
                (∏ i : Fin 2, if z i = w i then (if z i then (-1 : ℂ) else 1) else 0) *
                ((if (finAddEquiv (1 - 1) 2 (w ∘ finCongr (by omega))).1 =
                      (finAddEquiv (1 - 1) 2 (z ∘ finCongr (by omega))).1 then 1 else 0) *
                  if (finAddEquiv (1 - 1) 2 (w ∘ finCongr (by omega))).2 0 =
                      (finAddEquiv (1 - 1) 2 (w ∘ finCongr (by omega))).2 1 ∧
                    (finAddEquiv (1 - 1) 2 (z ∘ finCongr (by omega))).2 0 =
                      (finAddEquiv (1 - 1) 2 (z ∘ finCongr (by omega))).2 1 then 1 else 0)) =
              if z 0 = z 1 then 1 else 0 := by
            rw [Finset.sum_eq_single z
              (fun w _ hw => by
                obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
                rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul])
              (by simp)]
            have h0z : (finAddEquiv (1 - 1) 2 (z ∘ finCongr (by omega))).2 0 = z 0 := by
              rw [finAddEquiv_apply_snd]; rfl
            have h1z : (finAddEquiv (1 - 1) 2 (z ∘ finCongr (by omega))).2 1 = z 1 := by
              rw [finAddEquiv_apply_snd]; rfl
            simp only [↓reduceIte, h0z, h1z, and_self, one_mul, Fin.prod_univ_two]
            cases z 0 <;> cases z 1 <;> norm_num
          refine (Finset.sum_congr rfl fun z _ => hterm z).trans ?_
          have hfin : (Finset.univ : Finset (Fin 2 → Bool)) =
              {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
          rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          change (if false = false then (1 : ℂ) else 0) +
            ((if false = true then 1 else 0) +
              ((if true = false then 1 else 0) + (if true = true then 1 else 0))) = 2
          norm_num
        rw [htr]; norm_num
      have h1 : pauliCoeff (choiRep E₁) Pzz = 0 := by
        rw [pauliCoeff_eq_trace]
        have htr : (Pzz.toMatrix * choiRep E₁).trace = 0 := by
          rw [Matrix.trace]
          simp only [Matrix.diag_apply, Matrix.mul_apply, PauliString.toMatrix_apply,
            Pzz, SinglePauli.toMatrix_Z, Cslib.Quantum.pauliZ_apply, choiRep_apply, E₁,
            QuantumChannel.ofCPTP_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, cleanState,
            Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
          have hterm (z : Fin 2 → Bool) :
              (∑ w : Fin 2 → Bool,
                (∏ i : Fin 2, if z i = w i then (if z i then (-1 : ℂ) else 1) else 0) *
                ((Matrix.single (finAddEquiv 1 1 w).1 (finAddEquiv 1 1 z).1 (1 : ℂ)).trace *
                  if (fun _ => false) = (finAddEquiv 1 1 w).2 ∧
                    (fun _ => false) = (finAddEquiv 1 1 z).2 then 1 else 0)) =
              if z 1 = false then (if z 0 = true then -1 else 1) else 0 := by
            rw [Finset.sum_eq_single z
              (fun w _ hw => by
                obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
                rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul])
              (by simp)]
            rw [trace_single_eq]
            have hz1 : ∀ i : Fin 1, (finAddEquiv 1 1 z).2 i = z 1 := fun i => by
              fin_cases i; rw [finAddEquiv_apply_snd]; rfl
            have hcond : ((fun _ : Fin 1 => false) = (finAddEquiv 1 1 z).2) ↔ z 1 = false := by
              rw [funext_iff]
              constructor
              · intro h; rw [← hz1 0]; exact (h 0).symm
              · intro h i; rw [hz1 i]; exact h.symm
            simp only [↓reduceIte, and_self, hcond, Fin.prod_univ_two]
            cases z 0 <;> cases z 1 <;> norm_num
          refine (Finset.sum_congr rfl fun z _ => hterm z).trans ?_
          have hfin : (Finset.univ : Finset (Fin 2 → Bool)) =
              {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
          rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          change (if false = false then (if false = true then (-1 : ℂ) else 1) else 0) +
            ((if true = false then (if false = true then -1 else 1) else 0) +
              ((if false = false then (if true = true then -1 else 1) else 0) +
                (if true = false then (if true = true then -1 else 1) else 0))) = 0
          norm_num
        rw [htr]; simp
      simp only [Fin.sum_univ_two, α, Es, Matrix.cons_val_zero, Matrix.cons_val_one,
        pauliCoeff_add, pauliCoeff_smul, Complex.ofReal_one, Complex.ofReal_neg,
        one_mul, neg_one_mul, h0, h1]
      norm_num
    positivity
  rw [pauliWeightGt_eq_sum]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun P : PauliString 2 =>
      ‖pauliCoeff (∑ i : Fin 2, (α i : ℂ) • choiRep (Es i)) P‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ Pzz, hdeg⟩))

end Papers.arxiv_2311_09631
