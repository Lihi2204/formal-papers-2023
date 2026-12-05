module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.CoherentStates
public import Papers.arxiv_2302_05354.TensorPower
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Symmetric.Standard

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.GroupTheory.Perm.Support
import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Symmetric-Group Quantum Reference Frames (`S_n` on `{1, ..., n}`)

This module formalizes Section 3, Subsection 3.5 (*Example: Permutations*) of
*Quantum Reference Frames on Finite Homogeneous Spaces* (`arXiv:2302.05354v1`) by Jan Głowacki,
Leon Loveridge, and James Waldron, under standard Lean axioms.

## Main declarations

* `isPretransitive_perm_fin`, `not_isRegular_perm_fin`:
  pretransitivity of $S_n$ acting on $\mathrm{Fin}\;n$ and non-principality
  (`¬ IsRegular`) for $n > 2$.
* `standardSubrep`, `standardSubrep_eq_orthogonal_constVec`, `isCompl_span_constVec_standardSubrep`,
  `finrank_standardSubrep`, `standardRepresentation`, `standardRepresentationEquiv`,
  `isIrreducible_standardRepresentation`:
  the orthogonal decomposition $L^2(\mathrm{Fin}\;n) = \mathbb{C}\mathbf{1} \oplus \mathrm{Stand}$
  into the trivial subrepresentation and the $(n-1)$-dimensional irreducible standard
  representation $\mathrm{Stand} = \{f \mid \sum_i f(i) = 0\}$ ($n \ge 2$), bridged via
  `Representation.Equiv` to `TauCeti.standardRepresentation ℂ (Fin n)`.
* `unique_invariant_pureProj_perm`: uniqueness of $P_{\mathbf{1}}$ among $S_n$-invariant pure
  states on $B(L^2(\mathrm{Fin}\;n))$ for $n > 2$.
* `stabilizer_perm_fin_eq_conj`, `conjPermTensorEquiv`:
  stabiliser conjugation $G_j = (j\;n) G_n (j\;n)$ and the induced unitary conjugation isomorphism
  between tensor-permutation invariants of $G_n$ and $G_j$.
* `initLastOpEquiv`, `initLastOpEquiv_symm_mapL_mem_stabilizer`,
  `permStabilizerSplitStarAlgHom`, `permStabilizerSplitEquiv`:
  factor splitting $B(\mathcal{H}^{\otimes (m+1)})^{S_m} \simeq_{\star}
  B(\mathcal{H}^{\otimes m})^{S_m} \otimes_{\mathbb{C}} B(\mathcal{H})$ for finite-dimensional
  $\mathcal{H}$, together with the general isometric conjugation identification for arbitrary
  Hilbert spaces $\mathcal{H}$.
* `yenOp_perm_last_opProd_of_section`, `yenOp_perm_last_opProd`,
  `restrictionMap_canonicalProj_yenOp_perm_last_opProd_of_smul`,
  `restrictionMap_canonicalProj_yenOp_perm_last_opProd`,
  `restrictionMap_canonicalProj_yenOp_perm_eq_conj`:
  exact evaluation of $\yen_{\mathrm{Fin.last}\;m}$ and
  $(\Gamma_{P_i} \circ \yen_{\mathrm{Fin.last}\;m})(A_1 \otimes \cdots \otimes A_{m+1})$ on
  $S_m$-invariant product operators using both arbitrary coset sections $\tau_i$ (permuting tensor
  slots by $\tau_i^{-1}$) and the involutive transposition coset representatives
  $\tau_i = \mathrm{swap}\;i\;(\mathrm{Fin.last}\;m)$ (repairing the statement discrepancy at
  `file.tex` lines 760–762 & 769–771), and the isomorphism $\Gamma_{P_i} \circ \yen_j$ (`file.tex`
  line 765) for arbitrary $i, j$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 3.5 (*Example:
  Permutations*):
  - Transitivity, stabilisers, and coset bijection: `isPretransitive_perm_fin`,
    `not_isRegular_perm_fin`, `permCastSuccEquivStabilizer`,
    `stabilizer_perm_fin_eq_conj`.
  - Decomposition $L^2(\mathrm{Fin}\;n) = \mathbb{C}\mathbf{1} \oplus \mathrm{Stand}$,
    irreducibility, and uniqueness of $P_{\mathbf{1}}$: `standardSubrep`,
    `isCompl_span_constVec_standardSubrep`, `finrank_standardSubrep`,
    `standardRepresentationEquiv`, `isIrreducible_standardRepresentation`,
    `unique_invariant_pureProj_perm`.
  - Stabiliser splitting and action on product operators: `initLastOpEquiv`,
    `permStabilizerSplitStarAlgHom`, `permStabilizerSplitEquiv`,
    `yenOp_perm_last_opProd_of_section`, `yenOp_perm_last_opProd`,
    `restrictionMap_canonicalProj_yenOp_perm_last_opProd_of_smul`,
    `restrictionMap_canonicalProj_yenOp_perm_last_opProd`,
    `restrictionMap_canonicalProj_yenOp_perm_eq_conj`.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2302_05354

/-! ### Pretransitivity, Non-Principality, and Stabiliser Conjugation on `Fin n` -/

section PermActionSetup

/-- `Equiv.Perm (Fin n)` acts pretransitively on `Fin n`. -/
theorem isPretransitive_perm_fin (n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Fin n) := by
  refine ⟨fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩⟩

local instance instIsPretransitivePermFin (n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Fin n) :=
  isPretransitive_perm_fin n

/-- For `n > 2`, the `S_n`-action on `Fin n` is not a principal homogeneous space (`¬ IsRegular`,
since every point stabiliser is nontrivial). -/
theorem not_isRegular_perm_fin {n : ℕ} (hn : 2 < n) :
    ¬ IsRegular (Equiv.Perm (Fin n)) (Fin n) := by
  intro hprin
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h12 : i₁ ≠ i₂ := by
    intro h; have := congr_arg Fin.val h; dsimp [i₁, i₂] at this; omega
  have h01 : i₀ ≠ i₁ := by
    intro h; have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
  have h02 : i₀ ≠ i₂ := by
    intro h; have := congr_arg Fin.val h; dsimp [i₀, i₂] at this; omega
  have hstab : Equiv.swap i₁ i₂ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) i₀ := by
    rw [MulAction.mem_stabilizer_iff]
    exact Equiv.swap_apply_of_ne_of_ne h01 h02
  have hbot := (isRegular_iff_stabilizer_eq_bot i₀).mp hprin
  rw [hbot, Subgroup.mem_bot] at hstab
  have hne : Equiv.swap i₁ i₂ ≠ 1 := by
    intro h1
    have := Equiv.Perm.congr_fun h1 i₁
    rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact h12 this.symm
  exact hne hstab

/-- The stabiliser of `j : Fin (m + 1)` in `S_{m + 1}` is the `(j, last m)`-conjugate of the
stabiliser of `Fin.last m`. -/
theorem stabilizer_perm_fin_eq_conj (m : ℕ) (j : Fin (m + 1)) :
    MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) j =
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)).map
        (MulAut.conj (Equiv.swap j (Fin.last m))).toMonoidHom := by
  have hj : (Equiv.swap j (Fin.last m)) • Fin.last m = j := Equiv.swap_apply_right j (Fin.last m)
  conv_lhs => rw [← hj]
  exact stabilizer_smul_eq (Equiv.Perm (Fin (m + 1))) (Equiv.swap j (Fin.last m)) (Fin.last m)

end PermActionSetup

/-! ### Decomposition `L²(Fin n) = ℂ 𝟏 ⊕ Stand`, Irreducibility, and Unique Pure State -/

section StandardRepresentation

/-- The standard `(n - 1)`-dimensional subspace `{ f ∈ L²(Fin n) | ∑ i, f i = 0 }`. -/
def standardSubrep (n : ℕ) : Submodule ℂ (l2Space (Fin n)) where
  carrier := { f | ∑ i : Fin n, f i = 0 }
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib]
    rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hf, mul_zero]

@[simp]
theorem mem_standardSubrep_iff {n : ℕ} {f : l2Space (Fin n)} :
    f ∈ standardSubrep n ↔ ∑ i : Fin n, f i = 0 := Iff.rfl

/-- `standardSubrep n` equals the orthogonal complement of `ℂ ∙ constVec (Fin n)`. -/
theorem standardSubrep_eq_orthogonal_constVec (n : ℕ) :
    standardSubrep n = (ℂ ∙ constVec (Fin n))ᗮ := by
  ext f
  rw [mem_standardSubrep_iff, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_constVec_left]

/-- `L²(Fin n)` decomposes as the direct sum `ℂ ∙ 𝟏 ⊕ standardSubrep n`. -/
theorem isCompl_span_constVec_standardSubrep (n : ℕ) :
    IsCompl (ℂ ∙ constVec (Fin n)) (standardSubrep n) := by
  rw [standardSubrep_eq_orthogonal_constVec]
  exact Submodule.isCompl_orthogonal (ℂ ∙ constVec (Fin n))

/-- Dimension of `standardSubrep (m + 1)` is `m` (i.e., `n - 1` for `n = m + 1`). -/
theorem finrank_standardSubrep (m : ℕ) :
    Module.finrank ℂ (standardSubrep (m + 1)) = m := by
  have hcomp := isCompl_span_constVec_standardSubrep (m + 1)
  have hadd := Submodule.finrank_add_eq_of_isCompl hcomp
  have hline : Module.finrank ℂ (ℂ ∙ constVec (Fin (m + 1))) = 1 :=
    finrank_span_singleton (constVec_ne_zero (Fin (m + 1)))
  rw [hline, finrank_l2Space, Fintype.card_fin] at hadd
  omega

/-- `standardSubrep n` is `S_n`-invariant under `frameRepRepresentation`. -/
theorem standardSubrep_invariant (n : ℕ) (σ : Equiv.Perm (Fin n)) {f : l2Space (Fin n)}
    (hf : f ∈ standardSubrep n) :
    frameRepRepresentation (Equiv.Perm (Fin n)) (Fin n) σ f ∈ standardSubrep n := by
  rw [mem_standardSubrep_iff, frameRepRepresentation_apply]
  change ∑ i : Fin n, f (σ⁻¹ i) = 0
  exact (Equiv.sum_comp σ⁻¹ (fun i => f i)).trans hf

/-- `standardSubrep n` packaged as a `Subrepresentation` of `frameRepRepresentation`. -/
noncomputable def standardSubrepresentation (n : ℕ) :
    Subrepresentation (frameRepRepresentation (Equiv.Perm (Fin n)) (Fin n)) where
  toSubmodule := standardSubrep n
  apply_mem_toSubmodule σ _f hf := standardSubrep_invariant n σ hf

/-- The standard representation `Stand` of `S_n` as a `Representation ℂ (Equiv.Perm (Fin n))`. -/
noncomputable def standardRepresentation (n : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (standardSubrep n) :=
  (standardSubrepresentation n).toRepresentation

private noncomputable def monoidAlgebraToL2Space (n : ℕ) :
    MonoidAlgebra ℂ (Fin n) ≃ₗ[ℂ] l2Space (Fin n) :=
  (MonoidAlgebra.coeffLinearEquiv ℂ).trans
    ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm)

private lemma sumCoords_monoidAlgebra_eq_sum_coeff (n : ℕ) (v : MonoidAlgebra ℂ (Fin n)) :
    (MonoidAlgebra.basis (Fin n) ℂ).sumCoords v = ∑ i : Fin n, v.coeff i := by
  rw [congr_fun (MonoidAlgebra.basis (Fin n) ℂ).coe_sumCoords_of_fintype v, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.coord_apply, MonoidAlgebra.basis_repr]

private noncomputable def standardSubrepLinearEquiv (n : ℕ) :
    standardSubrep n ≃ₗ[ℂ]
      (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin n)) (Fin n)).toSubmodule where
  toFun f := ⟨(monoidAlgebraToL2Space n).symm f.1, by
    change (monoidAlgebraToL2Space n).symm f.1 ∈
      TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin n)) (Fin n)
    rw [TauCeti.mem_augmentationSubrepresentation_iff, sumCoords_monoidAlgebra_eq_sum_coeff]
    exact f.2⟩
  map_add' f g := Subtype.ext (map_add (monoidAlgebraToL2Space n).symm f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (monoidAlgebraToL2Space n).symm c f.1)
  invFun v := ⟨monoidAlgebraToL2Space n v.1, by
    rw [mem_standardSubrep_iff]
    have hv : v.1 ∈ TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin n)) (Fin n) := v.2
    rw [TauCeti.mem_augmentationSubrepresentation_iff, sumCoords_monoidAlgebra_eq_sum_coeff] at hv
    exact hv⟩
  left_inv f := Subtype.ext ((monoidAlgebraToL2Space n).right_inv f.1)
  right_inv v := Subtype.ext ((monoidAlgebraToL2Space n).left_inv v.1)

private lemma standardSubrepLinearEquiv_intertwines (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : standardSubrep n) :
    standardSubrepLinearEquiv n (standardRepresentation n σ f) =
      TauCeti.standardRepresentation ℂ (Fin n) σ (standardSubrepLinearEquiv n f) := by
  apply Subtype.ext
  rw [TauCeti.coe_standardRepresentation_apply]
  ext i
  rw [Representation.coeff_ofMulAction]
  rfl

/-- Canonical `Representation.Equiv` identifying `standardRepresentation n` on `standardSubrep n ⊆
L²(Fin n)` with `TauCeti.standardRepresentation ℂ (Fin n)`. -/
noncomputable def standardRepresentationEquiv (n : ℕ) :
    (standardRepresentation n).Equiv (TauCeti.standardRepresentation ℂ (Fin n)) :=
  Representation.Equiv.mk (standardSubrepLinearEquiv n) fun σ => by
    ext f : 1
    exact standardSubrepLinearEquiv_intertwines n σ f

/-- For `n ≥ 2`, the standard representation `Stand` of `S_n` on `standardSubrep n` is
irreducible. -/
theorem isIrreducible_standardRepresentation {n : ℕ} (hn : 2 ≤ n) :
    Representation.IsIrreducible (standardRepresentation n) := by
  have htau : (TauCeti.standardRepresentation ℂ (Fin n)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation (by simpa [Fintype.card_fin] using hn)
      (Or.inr (by simp [Fintype.card_fin]; omega))
  exact Representation.isIrreducible_of_linearEquiv (standardSubrepLinearEquiv n).symm
    (fun σ v => (standardSubrepLinearEquiv n).injective (by
      rw [LinearEquiv.apply_symm_apply, standardSubrepLinearEquiv_intertwines,
        LinearEquiv.apply_symm_apply]))
    htau

/-- For `n > 2`, `P_𝟏` is the unique `S_n`-invariant pure state projection on
`B(L²(Fin n))`. -/
theorem unique_invariant_pureProj_perm {n : ℕ} (hn : 2 < n) {φ : l2Space (Fin n)} (hφ : φ ≠ 0)
    (hinv : pureProj φ ∈ invariantSubalgebra
      (frameRep (G := Equiv.Perm (Fin n)) (X := Fin n)) ⊤) :
    pureProj φ = pureProj (constVec (Fin n)) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [invariant_pureProj_iff_character (Equiv.Perm (Fin n)) i₀ hφ] at hinv
  obtain ⟨χ, hχ_stab, hφ_eq⟩ := hinv
  have hχ_one : ∀ σ : Equiv.Perm (Fin n), χ σ = 1 := by
    have hle : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≤ χ.ker := by
      rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      rintro τ hτ
      obtain ⟨a, b, -, rfl⟩ := hτ
      have hthird : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
        have hcard : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have hlt : ({a, b} : Finset (Fin n)).card < Fintype.card (Fin n) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨c, hc.1, hc.2⟩
      obtain ⟨c, hca, hcb⟩ := hthird
      let γ : Equiv.Perm (Fin n) := Equiv.swap c i₀
      have hconj : γ * Equiv.swap a b * γ⁻¹ ∈
          MulAction.stabilizer (Equiv.Perm (Fin n)) i₀ := by
        rw [MulAction.mem_stabilizer_iff]
        change (γ * Equiv.swap a b * γ⁻¹) i₀ = i₀
        have hcγ : γ⁻¹ i₀ = c := by simp [γ]
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcγ,
          Equiv.swap_apply_of_ne_of_ne hca hcb]
        simp [γ]
      have hχconj : χ (γ * Equiv.swap a b * γ⁻¹) = 1 := hχ_stab _ hconj
      rw [map_mul, map_mul, map_inv, mul_assoc, mul_comm (χ (Equiv.swap a b)), ← mul_assoc,
        mul_inv_cancel, one_mul] at hχconj
      exact MonoidHom.mem_ker.mpr hχconj
    intro σ
    exact MonoidHom.mem_ker.mp (hle trivial)
  have hmem_fixed : φ ∈ fixedSubspace (frameRep (G := Equiv.Perm (Fin n)) (X := Fin n)) := by
    rw [mem_fixedSubspace_iff]
    intro σ
    rw [hφ_eq σ, hχ_one σ, Units.val_one, one_smul]
  rw [fixedSubspace_frameRep_eq_span_const, Submodule.mem_span_singleton] at hmem_fixed
  obtain ⟨c, rfl⟩ := hmem_fixed
  have hc : c ≠ 0 := fun hc0 => hφ (by simp [hc0])
  exact pureProj_smul hc

end StandardRepresentation

/-! ### Tensor-Permutation Algebra Splitting and Evaluation of `yen_n` and `Γ_{P_i} ∘ yen_j` -/

section PermTensorSplitting

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unitary conjugation isomorphism between the `G_n`-invariant and `G_j`-invariant subalgebras of
`B(H^{\otimes (m + 1)})`: `B(H^{\otimes (m + 1)})^{G_n} ≃⋆ₐ[ℂ] B(H^{\otimes (m + 1)})^{G_j}`. -/
noncomputable def conjPermTensorEquiv (m : ℕ) (j : Fin (m + 1)) :
    invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) ≃⋆ₐ[ℂ]
      invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) j) :=
  let U := HilbertTensorPower.permRep H (m + 1)
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  conjUnitaryEquivInvariant U U
    (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m))
    (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) j)
    (U σ)
    (fun h₂ hh₂ =>
      ⟨σ⁻¹ * h₂ * σ,
        by
          have hj : σ • Fin.last m = j := Equiv.swap_apply_right j (Fin.last m)
          rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hj,
            MulAction.mem_stabilizer_iff.mp hh₂, ← hj, inv_smul_smul],
        by
          have hu : (U σ).1 * star (U σ).1 = 1 :=
            congrArg Subtype.val (Unitary.mul_star_self (U σ))
          rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul,
            ← Unitary.coe_star]
          calc
            (U σ).1 * (star (U σ).1 * (U h₂).1 * (U σ).1) * star (U σ).1
                = ((U σ).1 * star (U σ).1) * (U h₂).1 * ((U σ).1 * star (U σ).1) := by
                  simp only [mul_assoc]
            _ = (U h₂).1 := by rw [hu, one_mul, mul_one]⟩)
    (fun h₁ hh₁ =>
      ⟨σ * h₁ * σ⁻¹,
        by
          have hj : σ • Fin.last m = j := Equiv.swap_apply_right j (Fin.last m)
          rw [MulAction.mem_stabilizer_iff, ← hj, mul_smul, mul_smul, inv_smul_smul,
            MulAction.mem_stabilizer_iff.mp hh₁],
        by
          rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul]
          rfl⟩)

omit [CompleteSpace H] in
@[simp]
theorem conjPermTensorEquiv_apply (m : ℕ) (j : Fin (m + 1))
    (A : invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m))) :
    (conjPermTensorEquiv H m j A).1 =
      conjAction (HilbertTensorPower.permRep H (m + 1)) (Equiv.swap j (Fin.last m)) A.1 := by
  rw [conjPermTensorEquiv, conjUnitaryEquivInvariant_apply, conjAction_apply]

/-- Unital `⋆`-algebra isomorphism
`B(H^{\otimes (m + 1)}) ≃⋆ₐ[ℂ] B(H^{\otimes m} ⊗ H)` induced by conjugating with
`(initLastEquiv m).symm`. -/
noncomputable def initLastOpEquiv (m : ℕ) :
    (HilbertTensorPower H (m + 1) →L[ℂ] HilbertTensorPower H (m + 1)) ≃⋆ₐ[ℂ]
      (HilbertTensor ℂ (HilbertTensorPower H m) H →L[ℂ]
        HilbertTensor ℂ (HilbertTensorPower H m) H) :=
  LinearIsometryEquiv.conjStarAlgEquiv (HilbertTensorPower.initLastEquiv (H := H) m).symm

omit [CompleteSpace H] in
theorem initLastOpEquiv_apply (m : ℕ)
    (T : HilbertTensorPower H (m + 1) →L[ℂ] HilbertTensorPower H (m + 1)) :
    initLastOpEquiv H m T =
      (HilbertTensorPower.initLastEquiv (H := H) m).symm.toLinearIsometry.toContinuousLinearMap ∘L
        T ∘L
        (HilbertTensorPower.initLastEquiv (H := H) m).toLinearIsometry.toContinuousLinearMap :=
  LinearIsometryEquiv.conjStarAlgEquiv_apply
    (HilbertTensorPower.initLastEquiv (H := H) m).symm T

omit [CompleteSpace H] in
@[simp]
theorem initLastOpEquiv_symm_apply (m : ℕ)
    (T : HilbertTensor ℂ (HilbertTensorPower H m) H →L[ℂ]
      HilbertTensor ℂ (HilbertTensorPower H m) H) :
    (initLastOpEquiv H m).symm T =
      (HilbertTensorPower.initLastEquiv (H := H) m).toLinearIsometry.toContinuousLinearMap ∘L
        T ∘L
        ((HilbertTensorPower.initLastEquiv (H := H) m).symm
          |>.toLinearIsometry.toContinuousLinearMap) := by
  unfold initLastOpEquiv
  rw [LinearIsometryEquiv.symm_conjStarAlgEquiv, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rfl

omit [CompleteSpace H] in
@[simp]
theorem initLastOpEquiv_opProd (m : ℕ) (A : Fin (m + 1) → (H →L[ℂ] H)) :
    initLastOpEquiv H m (HilbertTensorPower.opProd A) =
      HilbertTensor.mapL (HilbertTensorPower.opProd (Fin.init A)) (A (Fin.last m)) := by
  rw [initLastOpEquiv_apply]
  exact HilbertTensorPower.initLastEquiv_conj_opProd m A

/-- For any `S_m`-invariant operator `B ∈ B(H^{\otimes m})^{S_m}` and any `T ∈ B(H)`,
the tensor operator `(initLastEquiv m).symm (B ⊗ T)` belongs to `B(H^{\otimes (m + 1)})^{S_m}`. -/
theorem initLastOpEquiv_symm_mapL_mem_stabilizer (m : ℕ)
    (B : invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤) (T : H →L[ℂ] H) :
    (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T) ∈
      invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) := by
  let φ := initLastOpEquiv H m
  let φH := φ.toStarAlgHom
  rw [mem_invariantSubalgebra_iff]
  intro τ hτ
  apply φ.injective
  change φH (conjAction (HilbertTensorPower.permRep H (m + 1)) τ
      (φ.symm (HilbertTensor.mapL B.1 T))) =
    φ (φ.symm (HilbertTensor.mapL B.1 T))
  rw [conjAction_apply, map_mul φH, map_mul φH, map_star φH]
  simp only [φH, StarAlgEquiv.toStarAlgHom_apply, φ.apply_symm_apply]
  have hconj : φ (HilbertTensorPower.permRep H (m + 1) τ).1 =
      HilbertTensor.mapL (HilbertTensorPower.permRep H m
        ((HilbertTensorPower.permCastSuccEquivStabilizer m).symm ⟨τ, hτ⟩)).1 1 := by
    change initLastOpEquiv H m (HilbertTensorPower.permRep H (m + 1) τ).1 = _
    rw [initLastOpEquiv_apply]
    exact HilbertTensorPower.initLastEquiv_conj_permRep_stabilizer (H := H) m ⟨τ, hτ⟩
  rw [hconj, HilbertTensor.star_mapL, star_one, ← HilbertTensor.mapL_mul,
    ← HilbertTensor.mapL_mul, one_mul, mul_one]
  congr 1
  exact B.2 ((HilbertTensorPower.permCastSuccEquivStabilizer m).symm ⟨τ, hτ⟩) trivial

private noncomputable def starAlgHomOfBilin {A₁ A₂ A₃ : Type*}
    [Ring A₁] [Algebra ℂ A₁] [StarRing A₁] [StarModule ℂ A₁]
    [Ring A₂] [Algebra ℂ A₂] [StarRing A₂] [StarModule ℂ A₂]
    [Ring A₃] [Algebra ℂ A₃] [StarRing A₃]
    (mBilin : A₁ →ₗ[ℂ] A₂ →ₗ[ℂ] A₃)
    (hone : mBilin 1 1 = 1)
    (hmul : ∀ a₁ a₂ b₁ b₂, mBilin (a₁ * a₂) (b₁ * b₂) = mBilin a₁ b₁ * mBilin a₂ b₂)
    (hstar : ∀ a b, mBilin (star a) (star b) = star (mBilin a b)) :
    A₁ ⊗[ℂ] A₂ →⋆ₐ[ℂ] A₃ where
  toFun := TensorProduct.lift mBilin
  map_one' := by
    rw [Algebra.TensorProduct.one_def, TensorProduct.lift.tmul, hone]
  map_mul' u v := by
    induction u using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul, hmul]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
  map_zero' := map_zero (TensorProduct.lift mBilin)
  map_add' := map_add (TensorProduct.lift mBilin)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul, hone]
  map_star' u := by
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.star_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hstar]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [star_add, map_add, map_add, star_add, ih₁, ih₂]

private lemma bijective_of_matrixUnits {A₁ A₂ A₃ ι : Type*} [Fintype ι]
    [AddCommMonoid A₁] [Module ℂ A₁]
    [AddCommMonoid A₂] [Module ℂ A₂]
    [AddCommMonoid A₃] [Module ℂ A₃]
    (L : A₁ ⊗[ℂ] A₂ →ₗ[ℂ] A₃)
    (EOp : ι → ι → A₂)
    (coeff : ι → ι → A₂ → ℂ)
    (hOp_basis : ∀ T : A₂, T = ∑ r : ι, ∑ s : ι, coeff r s T • EOp r s)
    (sliceSub : ι → ι → A₃ →ₗ[ℂ] A₁)
    (hslice_tmul : ∀ (B : A₁) (T : A₂) (r s : ι),
      sliceSub r s (L (B ⊗ₜ[ℂ] T)) = coeff r s T • B)
    (hright_sum : ∀ A : A₃, ∑ r : ι, ∑ s : ι, L (sliceSub r s A ⊗ₜ[ℂ] EOp r s) = A) :
    Function.Bijective L := by
  let invTerm : ι → ι → A₃ →ₗ[ℂ] A₁ ⊗[ℂ] A₂ := fun r s =>
    (TensorProduct.mk ℂ A₁ A₂).flip (EOp r s) ∘ₗ sliceSub r s
  let invMap : A₃ →ₗ[ℂ] A₁ ⊗[ℂ] A₂ := ∑ r : ι, ∑ s : ι, invTerm r s
  have hcomp_id : invMap.comp L = LinearMap.id := by
    refine TensorProduct.ext' fun B T => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invMap, LinearMap.sum_apply, invTerm,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    have hrow : ∀ r : ι,
        (∑ s : ι, sliceSub r s (L (B ⊗ₜ[ℂ] T)) ⊗ₜ[ℂ] EOp r s) =
          B ⊗ₜ[ℂ] ∑ s : ι, coeff r s T • EOp r s := by
      intro r
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hslice_tmul B T r s, TensorProduct.smul_tmul]
    calc
      (∑ r : ι, ∑ s : ι, sliceSub r s (L (B ⊗ₜ[ℂ] T)) ⊗ₜ[ℂ] EOp r s)
          = ∑ r : ι, (B ⊗ₜ[ℂ] ∑ s : ι, coeff r s T • EOp r s) :=
            Finset.sum_congr rfl fun r _ => hrow r
      _ = B ⊗ₜ[ℂ] ∑ r : ι, ∑ s : ι, coeff r s T • EOp r s :=
            (TensorProduct.tmul_sum _ _ _).symm
      _ = B ⊗ₜ[ℂ] T := by rw [← hOp_basis T]
  have hleft : ∀ u, invMap (L u) = u := fun u => LinearMap.congr_fun hcomp_id u
  have hright : ∀ A, L (invMap A) = A := by
    intro A
    simp only [invMap, LinearMap.sum_apply, map_sum L, invTerm, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    exact hright_sum A
  exact Function.bijective_iff_has_inverse.mpr ⟨invMap, hleft, hright⟩

private noncomputable def permStabilizerSplitBilin (m : ℕ) :
    invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤ →ₗ[ℂ]
      (H →L[ℂ] H) →ₗ[ℂ]
      invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) where
  toFun B :=
    { toFun := fun T =>
        ⟨(initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T),
          initLastOpEquiv_symm_mapL_mem_stabilizer H m B T⟩
      map_add' := fun T₁ T₂ => Subtype.ext (by
        change (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 (T₁ + T₂)) =
          (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T₁) +
            (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T₂)
        rw [HilbertTensor.mapL_add_right]
        exact (initLastOpEquiv H m).symm.map_add' _ _)
      map_smul' := fun c T => Subtype.ext (by
        change (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 (c • T)) =
          c • (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T)
        rw [HilbertTensor.mapL_smul_right]
        exact (initLastOpEquiv H m).symm.map_smul' c _) }
  map_add' B₁ B₂ := by
    ext T : 1
    apply Subtype.ext
    change (initLastOpEquiv H m).symm (HilbertTensor.mapL (B₁.1 + B₂.1) T) =
      (initLastOpEquiv H m).symm (HilbertTensor.mapL B₁.1 T) +
        (initLastOpEquiv H m).symm (HilbertTensor.mapL B₂.1 T)
    rw [HilbertTensor.mapL_add_left]
    exact (initLastOpEquiv H m).symm.map_add' _ _
  map_smul' c B := by
    ext T : 1
    apply Subtype.ext
    change (initLastOpEquiv H m).symm (HilbertTensor.mapL (c • B.1) T) =
      c • (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T)
    rw [HilbertTensor.mapL_smul_left]
    exact (initLastOpEquiv H m).symm.map_smul' c _

/-- Unital `⋆`-algebra homomorphism
`B(H^{\otimes m})^{S_m} ⊗[ℂ] B(H) →⋆ₐ[ℂ] B(H^{\otimes (m + 1)})^{S_m}`
implementing the tensor factorisation of `S_m`-invariant operators. -/
noncomputable def permStabilizerSplitStarAlgHom (m : ℕ) :
    invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤ ⊗[ℂ] (H →L[ℂ] H) →⋆ₐ[ℂ]
      invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) :=
  starAlgHomOfBilin (permStabilizerSplitBilin H m)
    (Subtype.ext (by
      let ψ := (initLastOpEquiv H m).symm.toStarAlgHom
      change ψ (HilbertTensor.mapL 1 1) = 1
      rw [HilbertTensor.mapL_one_one, map_one ψ]))
    (fun B₁ B₂ T₁ T₂ => Subtype.ext (by
      change (initLastOpEquiv H m).symm (HilbertTensor.mapL (B₁.1 * B₂.1) (T₁ * T₂)) =
        (initLastOpEquiv H m).symm (HilbertTensor.mapL B₁.1 T₁) *
          (initLastOpEquiv H m).symm (HilbertTensor.mapL B₂.1 T₂)
      rw [HilbertTensor.mapL_mul]
      exact (initLastOpEquiv H m).symm.map_mul' _ _))
    (fun B T => Subtype.ext (by
      change (initLastOpEquiv H m).symm (HilbertTensor.mapL (star B.1) (star T)) =
        star ((initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T))
      rw [← HilbertTensor.star_mapL]
      exact (initLastOpEquiv H m).symm.map_star' _))

@[simp]
theorem permStabilizerSplitStarAlgHom_tmul (m : ℕ)
    (B : invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤) (T : H →L[ℂ] H) :
    (permStabilizerSplitStarAlgHom H m (B ⊗ₜ[ℂ] T)).1 =
      (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T) := by
  unfold permStabilizerSplitStarAlgHom starAlgHomOfBilin permStabilizerSplitBilin
  rfl

omit [CompleteSpace H] in
/-- Characterization of `B(H^{\otimes (m + 1)})^{S_m}` after conjugating by `initLastEquiv m`:
`initLastOpEquiv m A` commutes with `U(σ) ⊗ 1` for every `σ ∈ S_m`. -/
theorem initLastOpEquiv_mem_stabilizer_iff (m : ℕ)
    (A : HilbertTensorPower H (m + 1) →L[ℂ] HilbertTensorPower H (m + 1)) :
    A ∈ invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) ↔
      ∀ σ : Equiv.Perm (Fin m),
        Commute (HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H))
          (initLastOpEquiv H m A) := by
  let φ := initLastOpEquiv H m
  let φH := φ.toStarAlgHom
  rw [mem_invariantSubalgebra_iff_commute]
  refine ⟨fun h σ => ?_, fun h τ hτ => ?_⟩
  · have hτ : HilbertTensorPower.permCastSuccHom m σ ∈
        MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m) := by
      rw [← HilbertTensorPower.permCastSucc_stabilizer m]
      exact ⟨σ, rfl⟩
    have hcomm := congrArg φH (h _ hτ)
    have hcast : φH (HilbertTensorPower.permRep H (m + 1)
        (HilbertTensorPower.permCastSuccHom m σ)).1 =
        HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H) := by
      change initLastOpEquiv H m _ = _
      rw [initLastOpEquiv_apply]
      exact HilbertTensorPower.initLastEquiv_conj_permRep_castSucc (H := H) m σ
    rw [map_mul φH, map_mul φH] at hcomm
    rw [Commute, SemiconjBy, ← hcast]
    exact hcomm
  · have hcomm := h ((HilbertTensorPower.permCastSuccEquivStabilizer m).symm ⟨τ, hτ⟩)
    have hcast : HilbertTensor.mapL (HilbertTensorPower.permRep H m
        ((HilbertTensorPower.permCastSuccEquivStabilizer m).symm ⟨τ, hτ⟩)).1 (1 : H →L[ℂ] H) =
        φH (HilbertTensorPower.permRep H (m + 1) τ).1 := by
      change _ = initLastOpEquiv H m (HilbertTensorPower.permRep H (m + 1) τ).1
      rw [initLastOpEquiv_apply]
      exact (HilbertTensorPower.initLastEquiv_conj_permRep_stabilizer (H := H) m ⟨τ, hτ⟩).symm
    change Commute _ (φH A) at hcomm
    rw [Commute, SemiconjBy, hcast, ← map_mul φH, ← map_mul φH] at hcomm
    exact φ.injective hcomm

private lemma rightSlice_initLastOpEquiv_mem_invariantSubalgebra (m : ℕ) (x y : H)
    (A : invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m))) :
    HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1) ∈
      invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤ := by
  rw [mem_invariantSubalgebra_iff_commute]
  intro σ _
  have hcomm := (initLastOpEquiv_mem_stabilizer_iff H m A.1).mp A.2 σ
  have hcomm_eq : HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H) ∘L
      initLastOpEquiv H m A.1 =
      initLastOpEquiv H m A.1 ∘L
        HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H) := hcomm.eq
  rw [Commute, SemiconjBy]
  change (HilbertTensorPower.permRep H m σ).1 ∘L
      HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1) =
    HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1) ∘L
      (HilbertTensorPower.permRep H m σ).1
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  calc
    inner ℂ u (((HilbertTensorPower.permRep H m σ).1 ∘L
        HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1)) v)
        = inner ℂ (star (HilbertTensorPower.permRep H m σ).1 u)
            (HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1) v) := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (HilbertTensor.tmul ℂ (star (HilbertTensorPower.permRep H m σ).1 u) x)
          ((initLastOpEquiv H m A.1) (HilbertTensor.tmul ℂ v y)) := by
        rw [HilbertTensor.inner_rightSlice_apply]
    _ = inner ℂ (HilbertTensor.mapL (star (HilbertTensorPower.permRep H m σ).1)
            (1 : H →L[ℂ] H) (HilbertTensor.tmul ℂ u x))
          ((initLastOpEquiv H m A.1) (HilbertTensor.tmul ℂ v y)) := by
        simp
    _ = inner ℂ (HilbertTensor.tmul ℂ u x)
          ((HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H) ∘L
            initLastOpEquiv H m A.1) (HilbertTensor.tmul ℂ v y)) := by
        have hadj : star (HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H)) =
            HilbertTensor.mapL (star (HilbertTensorPower.permRep H m σ).1) (1 : H →L[ℂ] H) := by
          rw [HilbertTensor.star_mapL, star_one]
        rw [ContinuousLinearMap.comp_apply, ← hadj, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (HilbertTensor.tmul ℂ u x)
          ((initLastOpEquiv H m A.1 ∘L
            HilbertTensor.mapL (HilbertTensorPower.permRep H m σ).1 (1 : H →L[ℂ] H))
            (HilbertTensor.tmul ℂ v y)) := by rw [hcomm_eq]
    _ = inner ℂ (HilbertTensor.tmul ℂ u x)
          ((initLastOpEquiv H m A.1)
            (HilbertTensor.tmul ℂ ((HilbertTensorPower.permRep H m σ).1 v) y)) := by
        simp
    _ = inner ℂ u
          ((HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1) ∘L
            (HilbertTensorPower.permRep H m σ).1) v) := by
        rw [ContinuousLinearMap.comp_apply, HilbertTensor.inner_rightSlice_apply]

private noncomputable def permStabilizerSliceSub (m : ℕ) (x y : H) :
    invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) →ₗ[ℂ]
      invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤ where
  toFun A :=
    ⟨HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1),
      rightSlice_initLastOpEquiv_mem_invariantSubalgebra H m x y A⟩
  map_add' A₁ A₂ := Subtype.ext (by
    have h1 : initLastOpEquiv H m (A₁.1 + A₂.1) =
        initLastOpEquiv H m A₁.1 + initLastOpEquiv H m A₂.1 :=
      (initLastOpEquiv H m).map_add' A₁.1 A₂.1
    change HilbertTensor.rightSlice x y (initLastOpEquiv H m (A₁.1 + A₂.1)) =
      HilbertTensor.rightSlice x y (initLastOpEquiv H m A₁.1) +
        HilbertTensor.rightSlice x y (initLastOpEquiv H m A₂.1)
    rw [h1, HilbertTensor.rightSlice_add])
  map_smul' c A := Subtype.ext (by
    have h1 : initLastOpEquiv H m (c • A.1) = c • initLastOpEquiv H m A.1 :=
      (initLastOpEquiv H m).map_smul' c A.1
    change HilbertTensor.rightSlice x y (initLastOpEquiv H m (c • A.1)) =
      c • HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1)
    rw [h1, HilbertTensor.rightSlice_smul])

private lemma permStabilizerSliceSub_apply_val (m : ℕ) (x y : H)
    (A : invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m))) :
    (permStabilizerSliceSub H m x y A).1 =
      HilbertTensor.rightSlice x y (initLastOpEquiv H m A.1) := rfl

omit [CompleteSpace H] in
private lemma op_eq_sum_ketBra_orthonormalBasis {ι : Type*} [Fintype ι]
    (bH : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    T = ∑ r : ι, ∑ s : ι, ⟪bH r, T (bH s)⟫_ℂ • ketBra (bH r) (bH s) := by
  ext w
  simp only [sum_apply, smul_apply, ketBra_apply, smul_smul]
  have hw : w = ∑ s : ι, ⟪bH s, w⟫_ℂ • bH s := by
    simpa only [bH.repr_apply_apply] using (bH.sum_repr w).symm
  have h1 : ∀ r : ι,
      (∑ s : ι, (⟪bH r, T (bH s)⟫_ℂ * ⟪bH s, w⟫_ℂ) • bH r) = ⟪bH r, T w⟫_ℂ • bH r := by
    intro r
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  simp_rw [h1]
  simpa only [bH.repr_apply_apply] using (bH.sum_repr (T w)).symm

omit [CompleteSpace H] in
private lemma sum_mapL_rightSlice_ketBra {K ι : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (bH : OrthonormalBasis ι ℂ H)
    (T : HilbertTensor ℂ K H →L[ℂ] HilbertTensor ℂ K H) :
    ∑ r : ι, ∑ s : ι,
      HilbertTensor.mapL (HilbertTensor.rightSlice (bH r) (bH s) T)
        (ketBra (bH r) (bH s)) = T := by
  refine HilbertTensor.hom_ext fun η f => HilbertTensor.ext_inner_tmul_left fun ξ g => ?_
  simp only [sum_apply, HilbertTensor.mapL_tmul, ketBra_apply]
  have hf : f = ∑ s : ι, ⟪bH s, f⟫_ℂ • bH s := by
    simpa only [bH.repr_apply_apply] using (bH.sum_repr f).symm
  have hg : g = ∑ r : ι, ⟪bH r, g⟫_ℂ • bH r := by
    simpa only [bH.repr_apply_apply] using (bH.sum_repr g).symm
  have hrow : ∀ r : ι,
      (∑ s : ι, HilbertTensor.tmul ℂ
        (HilbertTensor.rightSlice (bH r) (bH s) T η) (⟪bH s, f⟫_ℂ • bH r)) =
      HilbertTensor.tmul ℂ (HilbertTensor.rightSlice (bH r) f T η) (bH r) := by
    intro r
    have hterm : ∀ s : ι,
        HilbertTensor.tmul ℂ
          (HilbertTensor.rightSlice (bH r) (bH s) T η) (⟪bH s, f⟫_ℂ • bH r) =
        HilbertTensor.tmul ℂ
          ((⟪bH s, f⟫_ℂ • HilbertTensor.rightSlice (bH r) (bH s) T) η) (bH r) := by
      intro s
      rw [HilbertTensor.tmul_smul, ← HilbertTensor.smul_tmul', smul_apply]
    simp_rw [hterm]
    have hlin : (∑ s : ι, HilbertTensor.tmul ℂ
          ((⟪bH s, f⟫_ℂ • HilbertTensor.rightSlice (bH r) (bH s) T) η) (bH r)) =
        HilbertTensor.tmul ℂ
          (∑ s : ι, (⟪bH s, f⟫_ℂ • HilbertTensor.rightSlice (bH r) (bH s) T) η) (bH r) := by
      simp_rw [← HilbertTensor.tmulLeft_apply]
      exact (map_sum (HilbertTensor.tmulLeft ℂ (bH r)) _ _).symm
    rw [hlin, ← sum_apply]
    congr 1
    refine DFunLike.congr_fun ?_ η
    rw [HilbertTensor.eq_rightSlice_iff]
    intro u v
    simp only [sum_apply, smul_apply, inner_sum, inner_smul_right,
      HilbertTensor.inner_rightSlice_apply]
    have hterm2 : ∀ s : ι,
        ⟪bH s, f⟫_ℂ * inner ℂ (HilbertTensor.tmul ℂ u (bH r))
            (T (HilbertTensor.tmul ℂ v (bH s))) =
          inner ℂ (HilbertTensor.tmul ℂ u (bH r))
            (T (HilbertTensor.tmul ℂ v (⟪bH s, f⟫_ℂ • bH s))) := by
      intro s
      rw [HilbertTensor.tmul_smul, map_smul, inner_smul_right]
    simp_rw [hterm2, ← inner_sum, ← map_sum]
    have htmul_sum : (∑ s : ι, HilbertTensor.tmul ℂ v (⟪bH s, f⟫_ℂ • bH s)) =
        HilbertTensor.tmul ℂ v f := by
      simp_rw [← HilbertTensor.tmulRight_apply]
      rw [← map_sum, ← hf]
    rw [htmul_sum]
  simp_rw [hrow, inner_sum]
  have hinner_g : ∀ r : ι,
      inner ℂ (HilbertTensor.tmul ℂ ξ g)
        (HilbertTensor.tmul ℂ (HilbertTensor.rightSlice (bH r) f T η) (bH r)) =
      inner ℂ (HilbertTensor.tmul ℂ ξ (⟪bH r, g⟫_ℂ • bH r)) (T (HilbertTensor.tmul ℂ η f)) := by
    intro r
    rw [HilbertTensor.inner_tmul, HilbertTensor.inner_rightSlice_apply, HilbertTensor.tmul_smul,
      inner_smul_left, mul_comm, inner_conj_symm g (bH r)]
  simp_rw [hinner_g, ← sum_inner]
  have htmul_g : (∑ r : ι, HilbertTensor.tmul ℂ ξ (⟪bH r, g⟫_ℂ • bH r)) =
      HilbertTensor.tmul ℂ ξ g := by
    simp_rw [← HilbertTensor.tmulRight_apply]
    rw [← map_sum, ← hg]
  rw [htmul_g]

/-- For finite-dimensional `H`, `permStabilizerSplitStarAlgHom` is bijective and defines a unital
`⋆`-algebra isomorphism
`B(H^{\otimes m})^{S_m} ⊗[ℂ] B(H) ≃⋆ₐ[ℂ] B(H^{\otimes (m + 1)})^{S_{last m}}`. -/
theorem permStabilizerSplitStarAlgHom_bijective [FiniteDimensional ℂ H] (m : ℕ) :
    Function.Bijective (permStabilizerSplitStarAlgHom H m) := by
  classical
  have bH := stdOrthonormalBasis ℂ H
  let ι := Fin (Module.finrank ℂ H)
  exact bijective_of_matrixUnits
    (permStabilizerSplitStarAlgHom H m).toAlgHom.toLinearMap
    (fun r s => ketBra (bH r) (bH s))
    (fun r s T => ⟪bH r, T (bH s)⟫_ℂ)
    (op_eq_sum_ketBra_orthonormalBasis H bH)
    (fun r s => permStabilizerSliceSub H m (bH r) (bH s))
    (fun B T r s => Subtype.ext (by
      change HilbertTensor.rightSlice (bH r) (bH s)
          (initLastOpEquiv H m (permStabilizerSplitStarAlgHom H m (B ⊗ₜ[ℂ] T)).1) =
        ⟪bH r, T (bH s)⟫_ℂ • B.1
      rw [permStabilizerSplitStarAlgHom_tmul, (initLastOpEquiv H m).apply_symm_apply]
      exact HilbertTensor.rightSlice_mapL (bH r) (bH s) B.1 T))
    (fun A => Subtype.ext (by
      let φ := initLastOpEquiv H m
      let φH := φ.toStarAlgHom
      apply φ.injective
      have hval_sum : ∀ (s₁ : Finset ι)
          (g : ι → invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
            (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m))),
          (∑ x ∈ s₁, g x).1 = ∑ x ∈ s₁, (g x).1 := by
        intro s₁ g
        induction s₁ using Finset.cons_induction with
        | empty => rfl
        | cons a t _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          rfl
      change φH (∑ r : ι, ∑ s : ι, permStabilizerSplitStarAlgHom H m
          (permStabilizerSliceSub H m (bH r) (bH s) A ⊗ₜ[ℂ] ketBra (bH r) (bH s))).1 =
        φ A.1
      rw [hval_sum, map_sum φH]
      have hrow_r : ∀ r : ι,
          φH (∑ s : ι, permStabilizerSplitStarAlgHom H m
            (permStabilizerSliceSub H m (bH r) (bH s) A ⊗ₜ[ℂ] ketBra (bH r) (bH s))).1 =
          ∑ s : ι, HilbertTensor.mapL
            (HilbertTensor.rightSlice (bH r) (bH s) (φ A.1)) (ketBra (bH r) (bH s)) := by
        intro r
        rw [hval_sum, map_sum φH]
        refine Finset.sum_congr rfl fun s _ => ?_
        change φ (permStabilizerSplitStarAlgHom H m
            (permStabilizerSliceSub H m (bH r) (bH s) A ⊗ₜ[ℂ] ketBra (bH r) (bH s))).1 = _
        rw [permStabilizerSplitStarAlgHom_tmul, φ.apply_symm_apply,
          permStabilizerSliceSub_apply_val]
      calc
        (∑ r : ι, φH (∑ s : ι, permStabilizerSplitStarAlgHom H m
            (permStabilizerSliceSub H m (bH r) (bH s) A ⊗ₜ[ℂ] ketBra (bH r) (bH s))).1)
            = ∑ r : ι, ∑ s : ι, HilbertTensor.mapL
                (HilbertTensor.rightSlice (bH r) (bH s) (φ A.1)) (ketBra (bH r) (bH s)) :=
              Finset.sum_congr rfl fun r _ => hrow_r r
        _ = φ A.1 := sum_mapL_rightSlice_ketBra H bH (φ A.1)))

/-- For finite-dimensional `H`, the unital `⋆`-algebra isomorphism
`B(H^{\otimes m})^{S_m} ⊗[ℂ] B(H) ≃⋆ₐ[ℂ] B(H^{\otimes (m + 1)})^{S_m}`. -/
noncomputable def permStabilizerSplitEquiv [FiniteDimensional ℂ H] (m : ℕ) :
    invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤ ⊗[ℂ] (H →L[ℂ] H) ≃⋆ₐ[ℂ]
      invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
        (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) :=
  StarAlgEquiv.ofBijective (permStabilizerSplitStarAlgHom H m)
    (permStabilizerSplitStarAlgHom_bijective H m)

@[simp]
theorem permStabilizerSplitEquiv_tmul [FiniteDimensional ℂ H] (m : ℕ)
    (B : invariantSubalgebra (HilbertTensorPower.permRep H m) ⊤) (T : H →L[ℂ] H) :
    (permStabilizerSplitEquiv H m (B ⊗ₜ[ℂ] T)).1 =
      (initLastOpEquiv H m).symm (HilbertTensor.mapL B.1 T) := by
  rw [permStabilizerSplitEquiv, StarAlgEquiv.coe_ofBijective]
  exact permStabilizerSplitStarAlgHom_tmul H m B T

omit [CompleteSpace H] in
/-- An operator product `opProd A` on `HilbertTensorPower H (m + 1)` belongs to the `S_m`-invariant
subalgebra `B(H^{\otimes (m + 1)})^{G_{last m}}` whenever `A` takes a constant value on the first
`m` coordinates `Fin.castSucc k`. -/
theorem opProd_mem_invariantSubalgebra_perm_last_of_const_init (m : ℕ)
    (A : Fin (m + 1) → (H →L[ℂ] H))
    (hconst : ∀ k₁ k₂ : Fin m, A (Fin.castSucc k₁) = A (Fin.castSucc k₂)) :
    HilbertTensorPower.opProd A ∈ invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) := by
  rw [mem_invariantSubalgebra_iff]
  intro τ hτ
  have hlast : τ (Fin.last m) = Fin.last m := hτ
  have hlast_symm : τ.symm (Fin.last m) = Fin.last m :=
    (Equiv.symm_apply_eq τ).mpr hlast.symm
  rw [conjAction_apply_comp, HilbertTensorPower.conj_permRep_opProd]
  congr 1
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact congrArg A hlast_symm
  · intro k
    have hne : τ.symm (Fin.castSucc k) ≠ Fin.last m := fun h =>
      Fin.castSucc_ne_last k (τ.symm.injective (h.trans hlast_symm.symm))
    let k' : Fin m := (τ.symm (Fin.castSucc k)).castLT (Fin.val_lt_last hne)
    have hk' : Fin.castSucc k' = τ.symm (Fin.castSucc k) := Fin.castSucc_castLT _ _
    rw [← hk', hconst k' k]

omit [CompleteSpace H] in
/-- For any coset section `s : Fin (m + 1) → Equiv.Perm (Fin (m + 1))` satisfying
`s i (Fin.last m) = i`, `yenOp (permRep H (m + 1)) (Fin.last m) ⟨opProd A, hA⟩` equals
`∑ i : Fin (m + 1), opProd (fun k => A ((s i)⁻¹ k)) ⊗ P_i` (permuting tensor slots by `(s i)⁻¹`). -/
theorem yenOp_perm_last_opProd_of_section (m : ℕ) (A : Fin (m + 1) → (H →L[ℂ] H))
    (hA : HilbertTensorPower.opProd A ∈ invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)))
    (s : Fin (m + 1) → Equiv.Perm (Fin (m + 1)))
    (hs : ∀ i : Fin (m + 1), s i • Fin.last m = i) :
    yenOp (HilbertTensorPower.permRep H (m + 1)) (Fin.last m) ⟨HilbertTensorPower.opProd A, hA⟩ =
      ∑ i : Fin (m + 1),
        HilbertTensor.mapL
          (HilbertTensorPower.opProd (fun k => A ((s i)⁻¹ k)))
          (canonicalProj i) := by
  rw [yenOp_eq_sum_orbit _ (Fin.last m) ⟨HilbertTensorPower.opProd A, hA⟩ s hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [conjAction_apply_comp, HilbertTensorPower.conj_permRep_opProd]
  rfl

omit [CompleteSpace H] in
/-- Using the involutive coset transversal `i ↦ swap i (Fin.last m)` for
`S_{m+1} / S_m ≃ Fin (m + 1)`,
`yenOp (permRep H (m + 1)) (Fin.last m) ⟨opProd A, hA⟩` equals
`∑ i : Fin (m + 1), opProd (fun k => A (Equiv.swap i (Fin.last m) k)) ⊗ P_i`. -/
theorem yenOp_perm_last_opProd (m : ℕ) (A : Fin (m + 1) → (H →L[ℂ] H))
    (hA : HilbertTensorPower.opProd A ∈ invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m))) :
    yenOp (HilbertTensorPower.permRep H (m + 1)) (Fin.last m) ⟨HilbertTensorPower.opProd A, hA⟩ =
      ∑ i : Fin (m + 1),
        HilbertTensor.mapL
          (HilbertTensorPower.opProd (fun k => A (Equiv.swap i (Fin.last m) k)))
          (canonicalProj i) := by
  rw [yenOp_perm_last_opProd_of_section H m A hA (fun i => Equiv.swap i (Fin.last m))
    (fun i => Equiv.swap_apply_right i (Fin.last m))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfn : (fun k => A ((Equiv.swap i (Fin.last m))⁻¹ k)) =
      (fun k => A (Equiv.swap i (Fin.last m) k)) :=
    funext fun k => by simp [Equiv.swap_inv]
  rw [hfn]

omit [CompleteSpace H] in
/-- For any permutation `τ : Equiv.Perm (Fin (m + 1))` with `τ (Fin.last m) = i`, restricting
`yen_{last m}(opProd A)` to `P_i` yields `opProd (fun k => A (τ⁻¹ k))`. -/
theorem restrictionMap_canonicalProj_yenOp_perm_last_opProd_of_smul (m : ℕ)
    (A : Fin (m + 1) → (H →L[ℂ] H))
    (hA : HilbertTensorPower.opProd A ∈ invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)))
    (i : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 1))) (hτ : τ • Fin.last m = i) :
    restrictionMap (canonicalProj i)
        (yenOp (HilbertTensorPower.permRep H (m + 1)) (Fin.last m)
          ⟨HilbertTensorPower.opProd A, hA⟩) =
      HilbertTensorPower.opProd (fun k => A (τ⁻¹ k)) := by
  rw [restrictionMap_canonicalProj_yenOp_of_smul (HilbertTensorPower.permRep H (m + 1))
    (Fin.last m) i τ hτ ⟨HilbertTensorPower.opProd A, hA⟩,
    conjAction_apply_comp, HilbertTensorPower.conj_permRep_opProd]
  rfl

omit [CompleteSpace H] in
/-- Restricting `yen_{last m}(opProd A)` to `P_i` yields
`opProd (fun k => A (Equiv.swap i (Fin.last m) k))`, which lies in
`(B(H^{\otimes (m + 1)}))^{G_i}` (where `G_i = (i, last m) S_m (i, last m)`). -/
theorem restrictionMap_canonicalProj_yenOp_perm_last_opProd (m : ℕ)
    (A : Fin (m + 1) → (H →L[ℂ] H))
    (hA : HilbertTensorPower.opProd A ∈ invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)))
    (i : Fin (m + 1)) :
    restrictionMap (canonicalProj i)
        (yenOp (HilbertTensorPower.permRep H (m + 1)) (Fin.last m)
          ⟨HilbertTensorPower.opProd A, hA⟩) =
      HilbertTensorPower.opProd (fun k => A (Equiv.swap i (Fin.last m) k)) := by
  rw [restrictionMap_canonicalProj_yenOp_perm_last_opProd_of_smul H m A hA i
    (Equiv.swap i (Fin.last m)) (Equiv.swap_apply_right i (Fin.last m))]
  exact congrArg HilbertTensorPower.opProd (funext fun k => by simp [Equiv.swap_inv])

omit [CompleteSpace H] in
/-- For any `i j : Fin (m + 1)`, the composite
`Γ_{P_i} ∘ yen_j : B(H^{\otimes (m + 1)})^{G_j} → B(H^{\otimes (m + 1)})^{G_i}` coincides with
`conjStabilizerEquiv (permRep H (m + 1)) (swap i j) j`, the unitary conjugation isomorphism
between `G_j`-invariants and `G_i`-invariants. -/
theorem restrictionMap_canonicalProj_yenOp_perm_eq_conj (m : ℕ) (i j : Fin (m + 1))
    (A : invariantSubalgebra (HilbertTensorPower.permRep H (m + 1))
      (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) j)) :
    restrictionMap (canonicalProj i) (yenOp (HilbertTensorPower.permRep H (m + 1)) j A) =
      (conjStabilizerEquiv (HilbertTensorPower.permRep H (m + 1)) (Equiv.swap i j) j A).1 := by
  have hs : (Equiv.swap i j : Equiv.Perm (Fin (m + 1))) • j = i := Equiv.swap_apply_right i j
  rw [conjStabilizerEquiv_apply,
    restrictionMap_canonicalProj_yenOp_of_smul (HilbertTensorPower.permRep H (m + 1))
      j i (Equiv.swap i j) hs A]

end PermTensorSplitting

end Papers.arxiv_2302_05354
