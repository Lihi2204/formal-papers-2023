module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.ControllabilityMain
public import Papers.arxiv_2302_05156.DAEStabilizability

import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Relative Genericity of Port-Hamiltonian Descriptor Stabilizability

Theorem 5.1 (`thm:stab`) and Corollary 5.2 (`Cor:stab-DAE-pH`) of `arXiv:2302.05156v1`
(Ilchmann, Kirchhoff, and Schaller, *Port-Hamiltonian descriptor systems are relative generically
controllable and stabilizable*): dimension criteria for relative generic stabilizability across
the three stabilizability notions in `sigmaH`, `sigmaSDH`, and `sigmaDH` (including the open
unstable-eigenvalue neighborhood construction when `ℓ = n + m` via continuity of polynomial
roots), `ℓ > n + m` complement genericity, unconstrained equivalences (`[IlchKirc21]` Theorem 3.3),
repaired Corollary 5.2 equivalences, literal Corollary 5.2 disproofs, and explicit non-vacuity.

## Main declarations

* `Papers.arxiv_2302_05156.stabilizabilityDimCond`: sharp `(ℓ, n, m)` condition for each
  `StabilizabilityConcept`.
* `Papers.arxiv_2302_05156.exists_open_nhds_daePencilComplex_rank_lt_openRHP`: open
  neighborhood around `(E₀, J₀ Q₀, B₀)` with a complex pencil rank drop in `openRightHalfPlane`
  for `ℓ = n + m`.
* `Papers.arxiv_2302_05156.isRelGenericVS_stabilizableSetH_iff`,
  `isRelGenericVS_stabilizableSetSDH_iff`, `isRelGenericVS_stabilizableSetDH_iff`,
  `isRelGenericVS_stabilizableSet*_compl_of_gt`: Theorem 5.1 (`thm:stab`).
* `Papers.arxiv_2302_05156.isGenericVS_stabilizableSet_iff`,
  `cor52_stabilizability_equiv_*`, `not_isGenericVS_stabilizableSet*`,
  `exists_counterexample_cor52_literal`: unconstrained criteria, repaired Corollary 5.2, and
  literal disproof.
* `Papers.arxiv_2302_05156.stabilizableSets_nonempty_111`,
  `concrete_dissipative_ph_111_mem_sets`: explicit concrete non-vacuity witnesses.

## Source correspondence

* Section 5 (`thm:stab`, `Cor:stab-DAE-pH`)

## Formalization Notes

* In Corollary 5.2 (`Cor:stab-DAE-pH`, lines 1946–1948 of `arXiv:2302.05156v1`), the prose swaps
  "generically" and "relative generically in `Σ_{ℓ,n,m}^H`" between port-Hamiltonian systems (which
  lie in the proper algebraic subset `{J = -J^*, E^* Q = Q^* E}` whenever `ℓ > 0` and are never
  Wonham-generic in ambient parameter space) and unconstrained systems `Σ_{ℓ,n,m}`. The repaired
  equivalences `cor52_stabilizability_equiv_*` match the proof citations (`[IlchKirc21]` Theorem 3.3
  and Theorem 5.1), while `not_isGenericVS_stabilizableSet*` and
  `exists_counterexample_cor52_literal` refute the literal statement under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_05156

open Matrix Polynomial Set Topology
open scoped ComplexOrder

/-! ### Dimension Conditions for Stabilizability (`thm:stab`) -/

/-- Sharp dimension condition on `(ℓ, n, m)` for (relative) generic stabilizability of type `s`. -/
def stabilizabilityDimCond (s : StabilizabilityConcept) (ℓ n m : ℕ) : Prop :=
  match s with
  | .behavioural => ℓ ≠ n + m
  | .complete => ℓ < n + m
  | .strong => ℓ < n + m

theorem stabilizabilityDimCond_def (s : StabilizabilityConcept) (ℓ n m : ℕ) :
    stabilizabilityDimCond s ℓ n m = match s with
      | .behavioural => ℓ ≠ n + m
      | .complete => ℓ < n + m
      | .strong => ℓ < n + m := by
  rfl

@[simp]
lemma stabilizabilityDimCond_behavioural (ℓ n m : ℕ) :
    stabilizabilityDimCond .behavioural ℓ n m ↔ ℓ ≠ n + m := by rfl

@[simp]
lemma stabilizabilityDimCond_complete (ℓ n m : ℕ) :
    stabilizabilityDimCond .complete ℓ n m ↔ ℓ < n + m := by rfl

@[simp]
lemma stabilizabilityDimCond_strong (ℓ n m : ℕ) :
    stabilizabilityDimCond .strong ℓ n m ↔ ℓ < n + m := by rfl

/-! ### Explicit Square-Case Witness `(E₀, J₀, Q₀, B₀)` and Open Unstable Neighborhood -/

private def instE₀ (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (ℓ n : ℕ) : Matrix (Fin ℓ) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def instJ₀ (𝕜 : Type*) [Ring 𝕜] (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) 𝕜 :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = (j : ℕ) then -1 else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0

private def instQ₀ (𝕜 : Type*) [Ring 𝕜] (ℓ n : ℕ) : Matrix (Fin ℓ) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) = n ∧ (j : ℕ) + 1 = n then -1 else 0

private def instB₀ (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (ℓ m n : ℕ) : Matrix (Fin ℓ) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) = n + (j : ℕ) then 1 else 0

private lemma instJ₀_skew (𝕜 : Type*) [Ring 𝕜] [StarRing 𝕜] (ℓ : ℕ) :
    instJ₀ 𝕜 ℓ = -(instJ₀ 𝕜 ℓ)ᴴ := by
  ext i j
  simp only [instJ₀, Matrix.of_apply, Matrix.neg_apply, Matrix.conjTranspose_apply]
  split_ifs <;> simp; omega

private lemma instE₀_conjTranspose_mul_instQ₀ (𝕜 : Type*) [RCLike 𝕜] (ℓ n : ℕ) :
    (instE₀ 𝕜 ℓ n)ᴴ * instQ₀ 𝕜 ℓ n = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.conjTranspose_apply, instE₀, instQ₀,
    Matrix.of_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hi : (i : ℕ) < n := i.2
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

private lemma inst_mem_sigmaH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    (instE₀ 𝕜 ℓ n, instJ₀ 𝕜 ℓ, instQ₀ 𝕜 ℓ n, instB₀ 𝕜 ℓ m n) ∈ sigmaH 𝕜 ℓ n m := by
  rw [mem_sigmaH_iff]
  exact ⟨instJ₀_skew 𝕜 ℓ, by rw [instE₀_conjTranspose_mul_instQ₀]; exact Matrix.PosSemidef.zero⟩

private lemma inst_mem_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    (instE₀ 𝕜 ℓ n, instJ₀ 𝕜 ℓ, 0, instQ₀ 𝕜 ℓ n, instB₀ 𝕜 ℓ m n) ∈ sigmaSDH 𝕜 ℓ n m := by
  rw [mem_sigmaSDH_iff]
  exact ⟨instJ₀_skew 𝕜 ℓ, Matrix.PosSemidef.zero,
    by rw [instE₀_conjTranspose_mul_instQ₀]; exact Matrix.PosSemidef.zero⟩

private lemma continuous_sum_finset {X R ι : Type*} [TopologicalSpace X] [AddCommMonoid R]
    [TopologicalSpace R] [ContinuousAdd R] (s : Finset ι) (f : ι → X → R)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma poly_sum_coeff {S ι : Type*} [Semiring S] (s : Finset ι) (f : ι → S[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  simp

private lemma continuous_polyCoeff_finsetProd {X 𝕜 ι : Type*} [TopologicalSpace X] [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] (s : Finset ι) (p : ι → X → 𝕜[X])
    (hp : ∀ i ∈ s, ∀ k : ℕ, Continuous fun x ↦ (p i x).coeff k) (r : ℕ) :
    Continuous fun x ↦ (∏ i ∈ s, p i x).coeff r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp only [Finset.prod_insert has, Polynomial.coeff_mul]
    exact continuous_sum_finset _
      (fun (kl : ℕ × ℕ) (x : X) ↦ (p a x).coeff kl.1 * (∏ i ∈ s, p i x).coeff kl.2)
      fun kl _ ↦ (hp a (Finset.mem_insert_self a s) kl.1).mul
        (ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) kl.2)

private lemma exists_mem_of_multiset_rel {α β : Type*} {r : α → β → Prop}
    {s : Multiset α} {t : Multiset β} (h : Multiset.Rel r s t) {a : α} (ha : a ∈ s) :
    ∃ b ∈ t, r a b := by
  induction h with
  | zero => simp at ha
  | @cons x y xs ys hxy _ ih =>
    rcases Multiset.mem_cons.mp ha with rfl | hx
    · exact ⟨y, Multiset.mem_cons_self _ _, hxy⟩
    · obtain ⟨b, hb, hrb⟩ := ih hx
      exact ⟨b, Multiset.mem_cons_of_mem hb, hrb⟩

private lemma exists_open_nhds_daePencilComplex_rank_lt_openRHP_add (𝕜 : Type*) [RCLike 𝕜]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ U : Set (DAETuple 𝕜 (n + m) n m), IsOpen U ∧
      conservativeToDAE (instE₀ 𝕜 (n + m) n, instJ₀ 𝕜 (n + m),
        instQ₀ 𝕜 (n + m) n, instB₀ 𝕜 (n + m) m n) ∈ U ∧
      ∀ T ∈ U, ∃ w ∈ openRightHalfPlane,
        (daePencilComplex T.1 T.2.1 T.2.2 w).rank < n + m := by
  let T₀ : DAETuple 𝕜 (n + m) n m :=
    conservativeToDAE (instE₀ 𝕜 (n + m) n, instJ₀ 𝕜 (n + m),
      instQ₀ 𝕜 (n + m) n, instB₀ 𝕜 (n + m) m n)
  have hEB0 : blockCols2 T₀.1 T₀.2.2 = 1 := by
    ext i k
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective k
    · rw [finSumFinEquiv_apply_left, blockCols2_apply_castAdd]
      simp only [T₀, conservativeToDAE_mk, instE₀, Matrix.of_apply, Matrix.one_apply,
        Fin.ext_iff, Fin.val_castAdd]
    · rw [finSumFinEquiv_apply_right, blockCols2_apply_natAdd]
      simp only [T₀, conservativeToDAE_mk, instB₀, Matrix.of_apply, Matrix.one_apply,
        Fin.ext_iff, Fin.val_natAdd]
  have hJQ_apply (i : Fin (n + m)) (j : Fin n) :
      (instJ₀ 𝕜 (n + m) * instQ₀ 𝕜 (n + m) n) i j =
        if (j : ℕ) + 1 = n then
          -(if (i : ℕ) + 1 = n then -1 else if n + 1 = (i : ℕ) then 1 else 0)
        else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨n, by omega⟩]
    · simp only [instJ₀, instQ₀, Matrix.of_apply, true_and]; split_ifs <;> simp
    · intro k _ hk
      have hkn : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext h)
      simp [instQ₀, hkn]
    · simp
  let M₀ : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜[X] := daePencilPoly T₀.1 T₀.2.1 T₀.2.2
  have hM₀_low : M₀.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < (k : ℕ) := hik
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hik'
      have hij : (i : ℕ) ≠ (j₁ : ℕ) := by omega
      have hj₁ : (j₁ : ℕ) < n := j₁.2
      simp only [M₀, T₀, conservativeToDAE_mk, daePencilPoly_def, finSumFinEquiv_apply_left,
        blockCols2_apply_castAdd, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, instE₀, Matrix.of_apply, hij, ↓reduceIte, map_zero, mul_zero, hJQ_apply]
      split_ifs <;> first | (simp; done) | omega
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hik'
      simp only [M₀, T₀, conservativeToDAE_mk, daePencilPoly_def, finSumFinEquiv_apply_right,
        blockCols2_apply_natAdd, Matrix.map_apply, instB₀, Matrix.of_apply]
      simp [show (i : ℕ) ≠ n + (j₂ : ℕ) by omega]
  have hM₀_diag (k : Fin (n + m)) :
      M₀ k k = if (k : ℕ) < n then
        (if (k : ℕ) + 1 = n then Polynomial.X - 1 else Polynomial.X) else 1 := by
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective k
    · have hj₁ : (j₁ : ℕ) < n := j₁.2
      simp only [M₀, T₀, conservativeToDAE_mk, daePencilPoly_def, finSumFinEquiv_apply_left,
        blockCols2_apply_castAdd, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, instE₀, Matrix.of_apply, Fin.val_castAdd, ↓reduceIte, map_one, mul_one,
        hJQ_apply, hj₁]
      by_cases hjn : (j₁ : ℕ) + 1 = n
      · simp [hjn]
      · simp [hjn]
    · simp only [M₀, T₀, conservativeToDAE_mk, daePencilPoly_def, finSumFinEquiv_apply_right,
        blockCols2_apply_natAdd, Matrix.map_apply, instB₀, Matrix.of_apply, Fin.val_natAdd]
      simp
  have hM₀_det : M₀.det = (Polynomial.X : 𝕜[X]) ^ (n - 1) * (Polynomial.X - 1) := by
    rw [Matrix.det_of_isLowerTriangular M₀ hM₀_low, Fin.prod_univ_add]
    have hright : (∏ j₂ : Fin m, M₀ (Fin.natAdd n j₂) (Fin.natAdd n j₂)) = 1 :=
      Finset.prod_eq_one fun j₂ _ ↦ by
        rw [hM₀_diag]; simp [Fin.val_natAdd]
    have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn1
    have hleft : (∏ j₁ : Fin n, M₀ (Fin.castAdd m j₁) (Fin.castAdd m j₁)) =
        (Polynomial.X : 𝕜[X]) ^ (n - 1) * (Polynomial.X - 1) := by
      rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
      have hhead : (∏ i : Fin (n - 1), M₀ (Fin.castAdd m (e (Fin.castSucc i)))
          (Fin.castAdd m (e (Fin.castSucc i)))) = (Polynomial.X : 𝕜[X]) ^ (n - 1) := by
        have hcongr : ∀ i : Fin (n - 1),
            M₀ (Fin.castAdd m (e (Fin.castSucc i))) (Fin.castAdd m (e (Fin.castSucc i))) =
              Polynomial.X := fun i ↦ by
          rw [hM₀_diag]
          have hi : ((e (Fin.castSucc i) : Fin n) : ℕ) < n - 1 := i.2
          simp only [Fin.val_castAdd, show ((e (Fin.castSucc i) : Fin n) : ℕ) < n by omega,
            ↓reduceIte, show ¬(((e (Fin.castSucc i) : Fin n) : ℕ) + 1 = n) by omega]
        simp [hcongr]
      have hlast : M₀ (Fin.castAdd m (e (Fin.last (n - 1))))
          (Fin.castAdd m (e (Fin.last (n - 1)))) = Polynomial.X - 1 := by
        rw [hM₀_diag]
        have hl : ((e (Fin.last (n - 1)) : Fin n) : ℕ) = n - 1 := rfl
        simp only [Fin.val_castAdd, hl, show n - 1 < n by omega, ↓reduceIte, hn1]
      rw [hhead, hlast]
    rw [hleft, hright, mul_one]
  let φ : 𝕜 →+* ℂ := (rclikeToComplex 𝕜).toRingHom
  let F : DAETuple 𝕜 (n + m) n m → ℂ[X] :=
    fun T ↦ (daePencilPoly T.1 T.2.1 T.2.2).det.map φ
  have hφ_cont : Continuous (fun z : 𝕜 ↦ φ z) := by
    have heq : (fun z : 𝕜 ↦ φ z) =
        fun z : 𝕜 ↦ (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I := by
      ext z; simp [φ, rclikeToComplex_def, Complex.ext_iff]
    rw [heq]
    exact (Complex.continuous_ofReal.comp RCLike.continuous_re).add
      ((Complex.continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)
  have hF_cont (r : ℕ) : Continuous (fun T : DAETuple 𝕜 (n + m) n m ↦ (F T).coeff r) := by
    have heq : (fun T : DAETuple 𝕜 (n + m) n m ↦ (F T).coeff r) =
        fun T ↦ φ ((daePencilPoly T.1 T.2.1 T.2.2).det.coeff r) := by
      ext T; simp [F]
    rw [heq]; refine hφ_cont.comp ?_
    have hdet_coeff :
        (fun T : DAETuple 𝕜 (n + m) n m ↦ (daePencilPoly T.1 T.2.1 T.2.2).det.coeff r) =
        fun T ↦ ∑ τ : Equiv.Perm (Fin (n + m)),
          ((Equiv.Perm.sign τ : ℤ) : 𝕜) *
            (∏ j : Fin (n + m), daePencilPoly T.1 T.2.1 T.2.2 (τ j) j).coeff r := by
      ext T; rw [Matrix.det_apply, poly_sum_coeff]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hdet_coeff]
    refine continuous_sum_finset Finset.univ _ fun τ _ ↦ continuous_const.mul ?_
    refine continuous_polyCoeff_finsetProd Finset.univ
      (fun j (T : DAETuple 𝕜 (n + m) n m) ↦ daePencilPoly T.1 T.2.1 T.2.2 (τ j) j)
      (fun j _ k ↦ ?_) r
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j
    · simp only [daePencilPoly_def, finSumFinEquiv_apply_left, blockCols2_apply_castAdd,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.coeff_sub]
      refine Continuous.sub ?_ ?_
      · rcases k with _ | _ | k
        · simp only [Polynomial.coeff_X_mul_zero]; exact continuous_const
        · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
          exact (continuous_apply j₁).comp ((continuous_apply (τ (Fin.castAdd m j₁))).comp
            continuous_fst)
        · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_C_succ]; exact continuous_const
      · rcases k with _ | k
        · simp only [Polynomial.coeff_C_zero]
          exact (continuous_apply j₁).comp ((continuous_apply (τ (Fin.castAdd m j₁))).comp
            (continuous_fst.comp continuous_snd))
        · simp only [Polynomial.coeff_C_succ]; exact continuous_const
    · simp only [daePencilPoly_def, finSumFinEquiv_apply_right, blockCols2_apply_natAdd,
        Matrix.map_apply]
      rcases k with _ | k
      · simp only [Polynomial.coeff_C_zero]
        exact (continuous_apply j₂).comp ((continuous_apply (τ (Fin.natAdd n j₂))).comp
          (continuous_snd.comp continuous_snd))
      · simp only [Polynomial.coeff_C_succ]; exact continuous_const
  let U₁ : Set (DAETuple 𝕜 (n + m) n m) := { T | (blockCols2 T.1 T.2.2).det ≠ 0 }
  have hU₁_open : IsOpen U₁ :=
    ((IsRealPolyMap.id (E := DAETuple 𝕜 (n + m) n m)).fst.blockCols2
      IsRealPolyMap.id.snd.snd).matrixDet.isZariskiOpenVS_ne_zero.isOpen
  have hT₀_U₁ : T₀ ∈ U₁ := by change (blockCols2 T₀.1 T₀.2.2).det ≠ 0; simp [hEB0]
  have hdeg : ∀ᶠ T in 𝓝 T₀, (F T).degree = (n : WithBot ℕ) := by
    refine Filter.Eventually.mono (hU₁_open.mem_nhds hT₀_U₁) fun T hTU ↦ ?_
    let idEmb : Fin (n + m) ↪o Fin (n + m) := ⟨Function.Embedding.refl _, Iff.rfl⟩
    obtain ⟨hnat, hcoeff⟩ := coeff_matrixMinor_daePencilPoly idEmb idEmb T.1 T.2.1 T.2.2
    have hγ : pencilMinorMaxDeg n idEmb = n := by
      rw [pencilMinorMaxDeg_def]
      change (∑ j : Fin (n + m), if (j : ℕ) < n then 1 else 0) = n
      rw [Fin.sum_univ_add]; simp
    have hminor_det (A : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜[X]) :
        matrixMinor idEmb idEmb A = A.det := by
      rw [matrixMinor_def]; rfl
    have hminor_detK (A : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜) :
        matrixMinor idEmb idEmb A = A.det := by
      rw [matrixMinor_def]; rfl
    rw [hγ] at hnat hcoeff
    rw [hminor_det] at hnat hcoeff
    rw [hminor_detK] at hcoeff
    have hFT_coeff : (F T).coeff n ≠ 0 := by
      rw [Polynomial.coeff_map, hcoeff]
      exact (rclikeToComplex_eq_zero (𝕜 := 𝕜)).not.mpr hTU
    have hFT_nat : (F T).natDegree = n :=
      le_antisymm ((Polynomial.natDegree_map_le).trans hnat)
        (Polynomial.le_natDegree_of_ne_zero hFT_coeff)
    have hFT_ne : F T ≠ 0 := fun h0 ↦ hFT_coeff (by simp [h0])
    rw [Polynomial.degree_eq_natDegree hFT_ne, hFT_nat]
  have hev := Polynomial.eventually_rel_roots_norm_sub_lt (B := DAETuple 𝕜 (n + m) n m)
    (F := F) (x₀ := T₀) (d := n) (fun i _ ↦ (hF_cont i).continuousAt) hdeg
    (ε := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨U, hU_sub, hU_open, hT₀_U⟩ := eventually_nhds_iff.mp hev
  refine ⟨U, hU_open, hT₀_U, fun T hTU ↦ ?_⟩
  have hFT₀ : F T₀ = (Polynomial.X : ℂ[X]) ^ (n - 1) * (Polynomial.X - 1) := by
    change M₀.det.map φ = _
    rw [hM₀_det]; simp
  have h1_root : (1 : ℂ) ∈ (F T₀).roots := by
    rw [hFT₀, Polynomial.mem_roots]
    · simp
    · exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero 1)
  obtain ⟨w, hw_root, hw_dist⟩ := exists_mem_of_multiset_rel (hU_sub T hTU) h1_root
  have hw_rhp : w ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]
    have hre_le : |1 - w.re| ≤ ‖(1 : ℂ) - w‖ := by
      simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm ((1 : ℂ) - w)
    linarith [(abs_lt.mp (hre_le.trans_lt hw_dist)).2]
  refine ⟨w, hw_rhp, (rank_lt_iff_forall_matrixMinor_eq_zero _).mpr fun σ' π' ↦ ?_⟩
  have hdet0 : (daePencilComplex T.1 T.2.1 T.2.2 w).det = 0 := by
    have hev0 : Polynomial.eval w (F T) = 0 := (Polynomial.mem_roots'.mp hw_root).2
    rw [← Polynomial.eval₂_eq_eval_map] at hev0
    let idEmb : Fin (n + m) ↪o Fin (n + m) := ⟨Function.Embedding.refl _, Iff.rfl⟩
    have hm := matrixMinor_daePencilComplex idEmb idEmb T.1 T.2.1 T.2.2 w
    rw [matrixMinor_def, matrixMinor_def] at hm
    change (daePencilComplex T.1 T.2.1 T.2.2 w).det = _ at hm
    rw [hm]; exact hev0
  let eσ' : Fin (n + m) ≃ Fin (n + m) := Equiv.ofBijective σ'
    ((Fintype.bijective_iff_injective_and_card σ').mpr ⟨σ'.injective, by simp⟩)
  let eπ' : Fin (n + m) ≃ Fin (n + m) := Equiv.ofBijective π'
    ((Fintype.bijective_iff_injective_and_card π').mpr ⟨π'.injective, by simp⟩)
  have hsub : (daePencilComplex T.1 T.2.1 T.2.2 w).submatrix σ' π' =
      ((daePencilComplex T.1 T.2.1 T.2.2 w).submatrix eσ' id).submatrix id eπ' := rfl
  rw [matrixMinor_def, hsub, Matrix.det_permute', Matrix.det_permute, hdet0, mul_zero, mul_zero]

/-- Open neighborhood witness for Theorem 5.1 (`ℓ = n + m`): there exists a conservative
port-Hamiltonian witness `S₀ ∈ sigmaH` (which also embeds into `sigmaSDH` with `R = 0`) and an
open neighborhood `U` of `conservativeToDAE S₀` in `DAETuple 𝕜 ℓ n m` on which `daePencilComplex`
drops rank at some `w ∈ openRightHalfPlane`. -/
theorem exists_open_nhds_daePencilComplex_rank_lt_openRHP (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (heq : ℓ = n + m) :
    ∃ S₀ : ConservativePHTuple 𝕜 ℓ n m, S₀ ∈ sigmaH 𝕜 ℓ n m ∧
      (S₀.1, S₀.2.1, 0, S₀.2.2.1, S₀.2.2.2) ∈ sigmaSDH 𝕜 ℓ n m ∧
      ∃ U : Set (DAETuple 𝕜 ℓ n m), IsOpen U ∧
        conservativeToDAE S₀ ∈ U ∧
        ∀ T ∈ U, ∃ w ∈ openRightHalfPlane,
          (daePencilComplex T.1 T.2.1 T.2.2 w).rank < ℓ := by
  subst heq
  obtain ⟨U, hU_open, hT₀, hU_drop⟩ :=
    exists_open_nhds_daePencilComplex_rank_lt_openRHP_add 𝕜 hn hm
  exact ⟨(instE₀ 𝕜 (n + m) n, instJ₀ 𝕜 (n + m), instQ₀ 𝕜 (n + m) n, instB₀ 𝕜 (n + m) m n),
    inst_mem_sigmaH 𝕜 (n + m) n m, inst_mem_sigmaSDH 𝕜 (n + m) n m, U, hU_open, hT₀, hU_drop⟩

/-! ### Theorem 5.1 (`thm:stab`): Relative Generic Stabilizability -/

private lemma isRelGenericVS_stabilizableSetH_of_cond (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept)
    (hs : stabilizabilityDimCond s ℓ n m) :
    IsRelGenericVS (stabilizableSetH 𝕜 ℓ n m s) (sigmaH 𝕜 ℓ n m) := by
  cases s with
  | behavioural =>
    simp only [stabilizabilityDimCond_behavioural] at hs
    refine (isRelGenericVS_inter_self_iff.mp ((isRelGenericVS_prop311SetC 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetI_of_ne 𝕜 hℓ hn hm hs))).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨⟨hC, hI⟩, hH⟩
    rw [mem_prop311SetC_iff] at hC; rw [mem_prop311SetI_iff] at hI
    rw [mem_stabilizableSetH_iff, isDAEStabilizable_behavioural,
      isBehaviourallyStabilizable_iff_rank]
    exact ⟨hH, fun z _ ↦ by simpa [hC] using hI z⟩
  | complete =>
    simp only [stabilizabilityDimCond_complete] at hs
    refine (isRelGenericVS_inter_self_iff.mp (((isRelGenericVS_prop311SetA 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetB 𝕜 ℓ n m)).inter
      (isRelGenericVS_prop311SetI_of_ne 𝕜 hℓ hn hm hs.ne))).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨⟨⟨hA, hB⟩, hI⟩, hH⟩
    rw [mem_prop311SetA_iff] at hA; rw [mem_prop311SetB_iff] at hB
    rw [mem_prop311SetI_iff] at hI
    rw [mem_stabilizableSetH_iff, isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank]
    refine ⟨hH, ?_, fun z _ ↦ ?_⟩
    · dsimp only at hA hB ⊢; omega
    · have hIz := hI z; dsimp only at hB hIz ⊢; omega
  | strong =>
    simp only [stabilizabilityDimCond_strong] at hs
    refine (isRelGenericVS_inter_self_iff.mp (((isRelGenericVS_prop311SetB 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetD 𝕜 ℓ n m)).inter
      (isRelGenericVS_prop311SetI_of_ne 𝕜 hℓ hn hm hs.ne))).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨⟨⟨hB, hD⟩, hI⟩, hH⟩
    rw [mem_prop311SetB_iff] at hB; rw [mem_prop311SetD_iff] at hD
    rw [mem_prop311SetI_iff] at hI
    rw [mem_stabilizableSetH_iff, isDAEStabilizable_strong, isStronglyStabilizable_iff_rank]
    refine ⟨hH, fun Z hZ ↦ ?_, fun z _ ↦ ?_⟩
    · have hDZ := hD Z hZ; dsimp only at hB hDZ ⊢; omega
    · have hIz := hI z; dsimp only at hB hIz ⊢; omega

private lemma isRelGenericVS_stabilizableSetSDH_of_cond (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept)
    (hs : stabilizabilityDimCond s ℓ n m) :
    IsRelGenericVS (stabilizableSetSDH 𝕜 ℓ n m s) (sigmaSDH 𝕜 ℓ n m) := by
  cases s with
  | behavioural =>
    simp only [stabilizabilityDimCond_behavioural] at hs
    refine (isRelGenericVS_inter_self_iff.mp ((isRelGenericVS_prop311SetG_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetJ_sigmaSDH_of_ne 𝕜 hℓ hn hm hs))).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨⟨hG, hJ⟩, hSDH⟩
    rw [mem_prop311SetG_iff] at hG; rw [mem_prop311SetJ_iff] at hJ
    rw [mem_stabilizableSetSDH_iff, isDAEStabilizable_behavioural,
      isBehaviourallyStabilizable_iff_rank]
    exact ⟨hSDH, fun z _ ↦ by simpa [hG] using hJ z⟩
  | complete =>
    simp only [stabilizabilityDimCond_complete] at hs
    refine (isRelGenericVS_inter_self_iff.mp (((isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m)).inter
      (isRelGenericVS_prop311SetJ_sigmaSDH_of_ne 𝕜 hℓ hn hm hs.ne))).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨⟨⟨hE, hF⟩, hJ⟩, hSDH⟩
    rw [mem_prop311SetE_iff] at hE; rw [mem_prop311SetF_iff] at hF
    rw [mem_prop311SetJ_iff] at hJ
    rw [mem_stabilizableSetSDH_iff, isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank]
    refine ⟨hSDH, ?_, fun z _ ↦ ?_⟩
    · dsimp only at hE hF ⊢; omega
    · have hJz := hJ z; dsimp only at hF hJz ⊢; omega
  | strong =>
    simp only [stabilizabilityDimCond_strong] at hs
    refine (isRelGenericVS_inter_self_iff.mp (((isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetH_sigmaSDH 𝕜 ℓ n m)).inter
      (isRelGenericVS_prop311SetJ_sigmaSDH_of_ne 𝕜 hℓ hn hm hs.ne))).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨⟨⟨hF, hH⟩, hJ⟩, hSDH⟩
    rw [mem_prop311SetF_iff] at hF; rw [mem_prop311SetH_iff] at hH
    rw [mem_prop311SetJ_iff] at hJ
    rw [mem_stabilizableSetSDH_iff, isDAEStabilizable_strong, isStronglyStabilizable_iff_rank]
    refine ⟨hSDH, fun Z hZ ↦ ?_, fun z _ ↦ ?_⟩
    · have hHZ := hH Z hZ; dsimp only at hF hHZ ⊢; omega
    · have hJz := hJ z; dsimp only at hF hJz ⊢; omega

private lemma not_isDAEStabilizable_of_rank_eb_of_rhp_drop {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (heq : ℓ = n + m) {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    (hEB : (blockCols2 E B).rank = min ℓ (n + m)) {w : ℂ} (hw : w ∈ closedRightHalfPlane)
    (hdrop : (daePencilComplex E A B w).rank < ℓ) (s : StabilizabilityConcept) :
    ¬ IsDAEStabilizable s E A B := by
  have hEAB : (blockCols3 E A B).rank = ℓ := by
    have hlow : (blockCols2 E B).rank ≤ (blockCols3 E A B).rank := by
      let c : Fin (n + m) → Fin (n + n + m) := fun j ↦ match finSumFinEquiv.symm j with
        | Sum.inl j₁ => Fin.castAdd m (Fin.castAdd n j₁)
        | Sum.inr j₂ => Fin.natAdd (n + n) j₂
      have hsub : (blockCols3 E A B).submatrix id c = blockCols2 E B := by
        ext i j; obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [c, blockCols3_def]
      rw [← hsub]; exact Matrix.rank_submatrix_le _ id c
    have hh := Matrix.rank_le_card_height (blockCols3 E A B)
    simp only [Fintype.card_fin] at hh; omega
  have hRat : (daePencilRatFunc E A B).rank = ℓ := by
    rw [rank_daePencilRatFunc_eq_min_of_rank_blockCols2 A hEB]; omega
  intro hs
  cases s with
  | complete =>
    rw [isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank] at hs
    have h1 := hs.2 w hw; omega
  | strong =>
    rw [isDAEStabilizable_strong, isStronglyStabilizable_iff_rank] at hs
    have h1 := hs.2 w hw; omega
  | behavioural =>
    rw [isDAEStabilizable_behavioural, isBehaviourallyStabilizable_iff_rank] at hs
    have h1 := hs w hw; omega

private lemma continuous_matrix_mul {X 𝕜 : Type*} {a b c : ℕ} [TopologicalSpace X]
    [Semiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
    (f : X → Matrix (Fin a) (Fin b) 𝕜) (g : X → Matrix (Fin b) (Fin c) 𝕜)
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x * g x := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simpa [Matrix.mul_apply] using continuous_sum_finset Finset.univ
    (fun k x ↦ f x i k * g x k j) fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp hg))

private lemma continuous_conservativeToDAE (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    Continuous (conservativeToDAE : ConservativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) := by
  have hce : (conservativeToDAE : ConservativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) =
      fun S ↦ (S.1, S.2.1 * S.2.2.1, S.2.2.2) := funext fun S ↦ conservativeToDAE_def S
  have hE : Continuous (fun S : ConservativePHTuple 𝕜 ℓ n m ↦ S.1) := continuous_fst
  have hJ : Continuous (fun S : ConservativePHTuple 𝕜 ℓ n m ↦ S.2.1) :=
    continuous_fst.comp continuous_snd
  have hQ : Continuous (fun S : ConservativePHTuple 𝕜 ℓ n m ↦ S.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hB : Continuous (fun S : ConservativePHTuple 𝕜 ℓ n m ↦ S.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  rw [hce]
  exact hE.prodMk ((continuous_matrix_mul _ _ hJ hQ).prodMk hB)

private lemma continuous_dissipativeToDAE (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    Continuous (dissipativeToDAE : DissipativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) := by
  have hce : (dissipativeToDAE : DissipativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) =
      fun S ↦ (S.1, (S.2.1 - S.2.2.1) * S.2.2.2.1, S.2.2.2.2) :=
    funext fun S ↦ dissipativeToDAE_def S
  have hE : Continuous (fun S : DissipativePHTuple 𝕜 ℓ n m ↦ S.1) := continuous_fst
  have hJ : Continuous (fun S : DissipativePHTuple 𝕜 ℓ n m ↦ S.2.1) :=
    continuous_fst.comp continuous_snd
  have hR : Continuous (fun S : DissipativePHTuple 𝕜 ℓ n m ↦ S.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hQ : Continuous (fun S : DissipativePHTuple 𝕜 ℓ n m ↦ S.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hB : Continuous (fun S : DissipativePHTuple 𝕜 ℓ n m ↦ S.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  rw [hce]
  exact hE.prodMk ((continuous_matrix_mul _ _ (hJ.sub hR) hQ).prodMk hB)

private lemma not_isRelGenericVS_stabilizableSetH_of_eq (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (heq : ℓ = n + m) (s : StabilizabilityConcept) :
    ¬ IsRelGenericVS (stabilizableSetH 𝕜 ℓ n m s) (sigmaH 𝕜 ℓ n m) := by
  intro hgen
  obtain ⟨S₀, hS₀H, _, U, hU_open, hT₀, hU_drop⟩ :=
    exists_open_nhds_daePencilComplex_rank_lt_openRHP 𝕜 hn hm heq
  let U_H : Set (ConservativePHTuple 𝕜 ℓ n m) := conservativeToDAE ⁻¹' U
  have hdense := isRelDense_iff_subset_closure.mp
    (hgen.inter (isRelGenericVS_prop311SetA 𝕜 ℓ n m)).isRelDense
  have hmem_cl : S₀ ∈ closure ((stabilizableSetH 𝕜 ℓ n m s ∩ prop311SetA 𝕜 ℓ n m) ∩
      sigmaH 𝕜 ℓ n m) := hdense hS₀H
  obtain ⟨S, hSU, ⟨hStab, hA⟩, _⟩ :=
    mem_closure_iff_nhds.mp hmem_cl U_H
      ((hU_open.preimage (continuous_conservativeToDAE 𝕜 ℓ n m)).mem_nhds hT₀)
  obtain ⟨w, hw, hdrop⟩ := hU_drop (conservativeToDAE S) hSU
  rw [conservativeToDAE_def] at hdrop
  rw [mem_prop311SetA_iff] at hA
  rw [mem_stabilizableSetH_iff] at hStab
  exact not_isDAEStabilizable_of_rank_eb_of_rhp_drop heq hA
    (mem_closedRightHalfPlane_iff.mpr (mem_openRightHalfPlane_iff.mp hw).le) hdrop s hStab.2

private lemma not_isRelGenericVS_stabilizableSetSDH_of_eq (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (heq : ℓ = n + m) (s : StabilizabilityConcept) :
    ¬ IsRelGenericVS (stabilizableSetSDH 𝕜 ℓ n m s) (sigmaSDH 𝕜 ℓ n m) := by
  intro hgen
  obtain ⟨S₀, _, hS₀SDH, U, hU_open, hT₀, hU_drop⟩ :=
    exists_open_nhds_daePencilComplex_rank_lt_openRHP 𝕜 hn hm heq
  let U_SDH : Set (DissipativePHTuple 𝕜 ℓ n m) := dissipativeToDAE ⁻¹' U
  let S₀_sdh : DissipativePHTuple 𝕜 ℓ n m := (S₀.1, S₀.2.1, 0, S₀.2.2.1, S₀.2.2.2)
  have hdense := isRelDense_iff_subset_closure.mp
    (hgen.inter (isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m)).isRelDense
  have hmem_cl : S₀_sdh ∈ closure ((stabilizableSetSDH 𝕜 ℓ n m s ∩ prop311SetE 𝕜 ℓ n m) ∩
      sigmaSDH 𝕜 ℓ n m) := hdense hS₀SDH
  have hT₀' : dissipativeToDAE S₀_sdh ∈ U := by
    rwa [dissipativeToDAE_def, sub_zero, ← conservativeToDAE_def]
  obtain ⟨S, hSU, ⟨hStab, hE⟩, _⟩ :=
    mem_closure_iff_nhds.mp hmem_cl U_SDH
      ((hU_open.preimage (continuous_dissipativeToDAE 𝕜 ℓ n m)).mem_nhds hT₀')
  obtain ⟨w, hw, hdrop⟩ := hU_drop (dissipativeToDAE S) hSU
  rw [dissipativeToDAE_def] at hdrop
  rw [mem_prop311SetE_iff] at hE
  rw [mem_stabilizableSetSDH_iff] at hStab
  exact not_isDAEStabilizable_of_rank_eb_of_rhp_drop heq hE
    (mem_closedRightHalfPlane_iff.mpr (mem_openRightHalfPlane_iff.mp hw).le) hdrop s hStab.2

/-- **Theorem 5.1 (`thm:stab`, `ℓ > n + m` complement in `sigmaH`)**: for `n + m < ℓ`, the
complements of completely and strongly stabilizable conservative systems are relative generic in
`sigmaH`. -/
theorem isRelGenericVS_stabilizableSetH_compl_of_gt (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hgt : n + m < ℓ) {s : StabilizabilityConcept}
    (hs : s = .complete ∨ s = .strong) :
    IsRelGenericVS (stabilizableSetH 𝕜 ℓ n m s)ᶜ (sigmaH 𝕜 ℓ n m) := by
  rcases hs with rfl | rfl
  · refine ((isRelGenericVS_prop311SetA 𝕜 ℓ n m).inter (isRelGenericVS_prop311SetB 𝕜 ℓ n m)).mono
      ?_
    rintro ⟨E, J, Q, B⟩ ⟨hA, hB⟩ hmem
    rw [mem_prop311SetA_iff] at hA; rw [mem_prop311SetB_iff] at hB
    rw [mem_stabilizableSetH_iff, isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank]
      at hmem
    dsimp only at hA hB hmem; omega
  · refine ((isRelGenericVS_prop311SetB 𝕜 ℓ n m).inter (isRelGenericVS_prop311SetD 𝕜 ℓ n m)).mono
      ?_
    rintro ⟨E, J, Q, B⟩ ⟨hB, hD⟩ hmem
    rw [mem_prop311SetB_iff] at hB; rw [mem_prop311SetD_iff] at hD
    rw [mem_stabilizableSetH_iff, isDAEStabilizable_strong, isStronglyStabilizable_iff_rank]
      at hmem
    obtain ⟨Z, hZ, _⟩ := exists_isKernelBasisMatrix E
    have hDZ := hD Z hZ; have hZeq := hmem.2.1 Z hZ
    dsimp only at hB hDZ hZeq; omega

/-- **Theorem 5.1 (`thm:stab`, `ℓ > n + m` complement in `sigmaSDH`)**: for `n + m < ℓ`, the
complements of completely and strongly stabilizable semi-dissipative systems are relative generic
in `sigmaSDH`. -/
theorem isRelGenericVS_stabilizableSetSDH_compl_of_gt (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hgt : n + m < ℓ) {s : StabilizabilityConcept}
    (hs : s = .complete ∨ s = .strong) :
    IsRelGenericVS (stabilizableSetSDH 𝕜 ℓ n m s)ᶜ (sigmaSDH 𝕜 ℓ n m) := by
  rcases hs with rfl | rfl
  · refine ((isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m)).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨hE, hF⟩ hmem
    rw [mem_prop311SetE_iff] at hE; rw [mem_prop311SetF_iff] at hF
    rw [mem_stabilizableSetSDH_iff, isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank]
      at hmem
    dsimp only at hE hF hmem; omega
  · refine ((isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetH_sigmaSDH 𝕜 ℓ n m)).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨hF, hH⟩ hmem
    rw [mem_prop311SetF_iff] at hF; rw [mem_prop311SetH_iff] at hH
    rw [mem_stabilizableSetSDH_iff, isDAEStabilizable_strong, isStronglyStabilizable_iff_rank]
      at hmem
    obtain ⟨Z, hZ, _⟩ := exists_isKernelBasisMatrix E
    have hHZ := hH Z hZ; have hZeq := hmem.2.1 Z hZ
    dsimp only at hF hHZ hZeq; omega

private lemma stabilizableSetDH_inter_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ)
    (s : StabilizabilityConcept) :
    stabilizableSetDH 𝕜 ℓ n m s ∩ sigmaDH 𝕜 ℓ n m =
      stabilizableSetSDH 𝕜 ℓ n m s ∩ sigmaDH 𝕜 ℓ n m := by
  ext S; simp only [Set.mem_inter_iff, stabilizableSetDH_def, stabilizableSetSDH_def,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hs⟩, hD⟩ ↦ ⟨⟨sigmaDH_subset_sigmaSDH hD, hs⟩, hD⟩,
    fun ⟨⟨_, hs⟩, hD⟩ ↦ ⟨⟨hD, hs⟩, hD⟩⟩

private lemma stabilizableSetDH_compl_inter_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ)
    (s : StabilizabilityConcept) :
    (stabilizableSetDH 𝕜 ℓ n m s)ᶜ ∩ sigmaDH 𝕜 ℓ n m =
      (stabilizableSetSDH 𝕜 ℓ n m s)ᶜ ∩ sigmaDH 𝕜 ℓ n m := by
  ext S; simp only [Set.mem_inter_iff, Set.mem_compl_iff, stabilizableSetDH_def,
    stabilizableSetSDH_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hs, hD⟩ ↦ ⟨fun ⟨_, hs'⟩ ↦ hs ⟨hD, hs'⟩, hD⟩,
    fun ⟨hs, hD⟩ ↦ ⟨fun ⟨_, hs'⟩ ↦ hs ⟨sigmaDH_subset_sigmaSDH hD, hs'⟩, hD⟩⟩

/-- **Theorem 5.1 (`thm:stab`, `ℓ > n + m` complement in `sigmaDH`)**: for `n + m < ℓ`, the
complements of completely and strongly stabilizable strictly dissipative systems are relative
generic in `sigmaDH`. -/
theorem isRelGenericVS_stabilizableSetDH_compl_of_gt (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hgt : n + m < ℓ) {s : StabilizabilityConcept}
    (hs : s = .complete ∨ s = .strong) :
    IsRelGenericVS (stabilizableSetDH 𝕜 ℓ n m s)ᶜ (sigmaDH 𝕜 ℓ n m) := by
  rw [isRelGenericVS_inter_self_iff, stabilizableSetDH_compl_inter_sigmaDH,
    ← isRelGenericVS_inter_self_iff, ← isRelGenericVS_iff_sigmaSDH_sigmaDH]
  exact isRelGenericVS_stabilizableSetSDH_compl_of_gt 𝕜 hn hgt hs

/-- **Theorem 5.1 (`thm:stab`, conservative systems)**: `stabilizableSetH 𝕜 ℓ n m s` is relative
generic in `sigmaH 𝕜 ℓ n m` if and only if `stabilizabilityDimCond s ℓ n m`. -/
theorem isRelGenericVS_stabilizableSetH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsRelGenericVS (stabilizableSetH 𝕜 ℓ n m s) (sigmaH 𝕜 ℓ n m) ↔
      stabilizabilityDimCond s ℓ n m := by
  refine ⟨fun hgen ↦ ?_, isRelGenericVS_stabilizableSetH_of_cond 𝕜 hℓ hn hm s⟩
  by_contra hns
  cases s with
  | behavioural =>
    simp only [stabilizabilityDimCond_behavioural, not_not] at hns
    exact not_isRelGenericVS_stabilizableSetH_of_eq 𝕜 hn hm hns .behavioural hgen
  | complete =>
    simp only [stabilizabilityDimCond_complete, not_lt] at hns
    rcases eq_or_lt_of_le hns with heq | hgt
    · exact not_isRelGenericVS_stabilizableSetH_of_eq 𝕜 hn hm heq.symm .complete hgen
    · exact ((isRelGenericVS_stabilizableSetH_compl_of_gt 𝕜 hn hgt (Or.inl rfl)).inter
        hgen).nonempty_inter (sigmaH_nonempty 𝕜 ℓ n m) |> fun ⟨_, ⟨hc, hs'⟩, _⟩ ↦ hc hs'
  | strong =>
    simp only [stabilizabilityDimCond_strong, not_lt] at hns
    rcases eq_or_lt_of_le hns with heq | hgt
    · exact not_isRelGenericVS_stabilizableSetH_of_eq 𝕜 hn hm heq.symm .strong hgen
    · exact ((isRelGenericVS_stabilizableSetH_compl_of_gt 𝕜 hn hgt (Or.inr rfl)).inter
        hgen).nonempty_inter (sigmaH_nonempty 𝕜 ℓ n m) |> fun ⟨_, ⟨hc, hs'⟩, _⟩ ↦ hc hs'

/-- **Theorem 5.1 (`thm:stab`, semi-dissipative systems)**: `stabilizableSetSDH` is relative
generic in `sigmaSDH` if and only if `stabilizabilityDimCond s ℓ n m`. -/
theorem isRelGenericVS_stabilizableSetSDH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsRelGenericVS (stabilizableSetSDH 𝕜 ℓ n m s) (sigmaSDH 𝕜 ℓ n m) ↔
      stabilizabilityDimCond s ℓ n m := by
  refine ⟨fun hgen ↦ ?_, isRelGenericVS_stabilizableSetSDH_of_cond 𝕜 hℓ hn hm s⟩
  by_contra hns
  cases s with
  | behavioural =>
    simp only [stabilizabilityDimCond_behavioural, not_not] at hns
    exact not_isRelGenericVS_stabilizableSetSDH_of_eq 𝕜 hn hm hns .behavioural hgen
  | complete =>
    simp only [stabilizabilityDimCond_complete, not_lt] at hns
    rcases eq_or_lt_of_le hns with heq | hgt
    · exact not_isRelGenericVS_stabilizableSetSDH_of_eq 𝕜 hn hm heq.symm .complete hgen
    · exact ((isRelGenericVS_stabilizableSetSDH_compl_of_gt 𝕜 hn hgt (Or.inl rfl)).inter
        hgen).nonempty_inter (sigmaSDH_nonempty 𝕜 ℓ n m) |> fun ⟨_, ⟨hc, hs'⟩, _⟩ ↦ hc hs'
  | strong =>
    simp only [stabilizabilityDimCond_strong, not_lt] at hns
    rcases eq_or_lt_of_le hns with heq | hgt
    · exact not_isRelGenericVS_stabilizableSetSDH_of_eq 𝕜 hn hm heq.symm .strong hgen
    · exact ((isRelGenericVS_stabilizableSetSDH_compl_of_gt 𝕜 hn hgt (Or.inr rfl)).inter
        hgen).nonempty_inter (sigmaSDH_nonempty 𝕜 ℓ n m) |> fun ⟨_, ⟨hc, hs'⟩, _⟩ ↦ hc hs'

/-- **Theorem 5.1 (`thm:stab`, strictly dissipative systems)**: `stabilizableSetDH` is relative
generic in `sigmaDH` if and only if `stabilizabilityDimCond s ℓ n m`. -/
theorem isRelGenericVS_stabilizableSetDH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsRelGenericVS (stabilizableSetDH 𝕜 ℓ n m s) (sigmaDH 𝕜 ℓ n m) ↔
      stabilizabilityDimCond s ℓ n m := by
  rw [isRelGenericVS_inter_self_iff, stabilizableSetDH_inter_sigmaDH,
    ← isRelGenericVS_inter_self_iff, ← isRelGenericVS_iff_sigmaSDH_sigmaDH]
  exact isRelGenericVS_stabilizableSetSDH_iff 𝕜 hℓ hn hm s

/-! ### Unconstrained Stabilizability, Repaired Corollary 5.2 (`Cor:stab-DAE-pH`), and Disproof -/

/-- Unconstrained DAE systems (`DAETuple`) are generically stabilizable in the sense of Wonham if
and only if `stabilizabilityDimCond s ℓ n m` (`[IlchKirc21]`, Theorem 3.3). -/
theorem isGenericVS_stabilizableSet_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsGenericVS (stabilizableSet 𝕜 ℓ n m s) ↔ stabilizabilityDimCond s ℓ n m := by
  have inter_gen {S₁ S₂ : Set (DAETuple 𝕜 ℓ n m)} (h₁ : IsGenericVS S₁) (h₂ : IsGenericVS S₂) :
      IsGenericVS (S₁ ∩ S₂) :=
    isRelGenericVS_univ_iff_isGenericVS.mp
      ((isRelGenericVS_univ_iff_isGenericVS.mpr h₁).inter
        (isRelGenericVS_univ_iff_isGenericVS.mpr h₂))
  have mono_gen {S₁ S₂ : Set (DAETuple 𝕜 ℓ n m)} (h₁ : IsGenericVS S₁) (hsub : S₁ ⊆ S₂) :
      IsGenericVS S₂ :=
    isRelGenericVS_univ_iff_isGenericVS.mp ((isRelGenericVS_univ_iff_isGenericVS.mpr h₁).mono hsub)
  refine ⟨fun hgen ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hns
    have hneq_drop (heq : ℓ = n + m) : False := by
      obtain ⟨S₀, _, _, U, hU_open, hT₀, hU_drop⟩ :=
        exists_open_nhds_daePencilComplex_rank_lt_openRHP 𝕜 hn hm heq
      have hrel := isRelGenericVS_univ_iff_isGenericVS.mpr hgen
      have hdense := isRelDense_iff_subset_closure.mp
        ((hrel.inter (isRelGenericVS_univ_iff_isGenericVS.mpr
          (isGenericVS_dae_rank_eb 𝕜 ℓ n m))).isRelDense)
      have hmem_cl : conservativeToDAE S₀ ∈
          closure ((stabilizableSet 𝕜 ℓ n m s ∩
            { T : DAETuple 𝕜 ℓ n m | (blockCols2 T.1 T.2.2).rank = min ℓ (n + m) }) ∩ Set.univ) :=
        hdense trivial
      obtain ⟨T, hTU, ⟨hStab, hEB⟩, _⟩ := mem_closure_iff_nhds.mp hmem_cl U (hU_open.mem_nhds hT₀)
      obtain ⟨w, hw, hdrop⟩ := hU_drop T hTU
      simp only [Set.mem_ofPred_eq] at hEB
      rw [mem_stabilizableSet_iff] at hStab
      exact not_isDAEStabilizable_of_rank_eb_of_rhp_drop heq hEB
        (mem_closedRightHalfPlane_iff.mpr (mem_openRightHalfPlane_iff.mp hw).le) hdrop s hStab
    have hgt_compl (hgt : n + m < ℓ) (hcs : s = .complete ∨ s = .strong) :
        IsGenericVS (stabilizableSet 𝕜 ℓ n m s)ᶜ := by
      rcases hcs with rfl | rfl
      · refine mono_gen (inter_gen (isGenericVS_dae_rank_eb 𝕜 ℓ n m)
          (isGenericVS_dae_rank_eab 𝕜 ℓ n m)) ?_
        rintro S ⟨hEB, hEAB⟩ hmem
        simp only [Set.mem_ofPred_eq] at hEB hEAB
        rw [mem_stabilizableSet_iff, isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank]
          at hmem
        omega
      · refine mono_gen (inter_gen (isGenericVS_dae_rank_eab 𝕜 ℓ n m)
          (isGenericVS_dae_rank_kernel 𝕜 ℓ n m)) ?_
        rintro S ⟨hEAB, hK⟩ hmem
        simp only [Set.mem_ofPred_eq] at hEAB hK
        rw [mem_stabilizableSet_iff, isDAEStabilizable_strong, isStronglyStabilizable_iff_rank]
          at hmem
        obtain ⟨Z, hZ, _⟩ := exists_isKernelBasisMatrix S.1
        have hKZ := hK Z hZ; have hZeq := hmem.1 Z hZ; omega
    cases s with
    | behavioural =>
      simp only [stabilizabilityDimCond_behavioural, not_not] at hns
      exact hneq_drop hns
    | complete =>
      simp only [stabilizabilityDimCond_complete, not_lt] at hns
      rcases eq_or_lt_of_le hns with heq | hgt
      · exact hneq_drop heq.symm
      · have hc := hgt_compl hgt (Or.inl rfl)
        obtain ⟨_, ⟨h1, h2⟩, _⟩ := ((isRelGenericVS_univ_iff_isGenericVS.mpr hc).inter
          (isRelGenericVS_univ_iff_isGenericVS.mpr hgen)).nonempty_inter
            (Set.univ_nonempty (α := DAETuple 𝕜 ℓ n m))
        exact h1 h2
    | strong =>
      simp only [stabilizabilityDimCond_strong, not_lt] at hns
      rcases eq_or_lt_of_le hns with heq | hgt
      · exact hneq_drop heq.symm
      · have hc := hgt_compl hgt (Or.inr rfl)
        obtain ⟨_, ⟨h1, h2⟩, _⟩ := ((isRelGenericVS_univ_iff_isGenericVS.mpr hc).inter
          (isRelGenericVS_univ_iff_isGenericVS.mpr hgen)).nonempty_inter
            (Set.univ_nonempty (α := DAETuple 𝕜 ℓ n m))
        exact h1 h2
  · let c : ControllabilityConcept := match s with
      | .behavioural => .behavioural | .complete => .complete | .strong => .strong
    have hc : controllabilityDimCond c ℓ n m := by cases s <;> simpa [c] using hs
    refine mono_gen ((isGenericVS_controllableSet_iff 𝕜 hℓ hn hm c).mpr hc) fun ⟨E, A, B⟩ hC ↦ ?_
    cases s with
    | behavioural =>
      rw [mem_controllableSet_iff, isDAEControllable_behavioural,
        isBehaviourallyControllable_iff_rank] at hC
      rw [mem_stabilizableSet_iff, isDAEStabilizable_behavioural,
        isBehaviourallyStabilizable_iff_rank]
      exact fun z _ ↦ hC z
    | complete =>
      rw [mem_controllableSet_iff, isDAEControllable_complete,
        isCompletelyControllable_iff_rank] at hC
      rw [mem_stabilizableSet_iff, isDAEStabilizable_complete,
        isCompletelyStabilizable_iff_rank]
      exact ⟨hC.1, fun z _ ↦ hC.2 z⟩
    | strong =>
      rw [mem_controllableSet_iff, isDAEControllable_strong,
        isStronglyControllable_iff_rank] at hC
      rw [mem_stabilizableSet_iff, isDAEStabilizable_strong,
        isStronglyStabilizable_iff_rank]
      exact ⟨hC.1, fun z _ ↦ hC.2 z⟩

/-- **Repaired Corollary 5.2 (`Cor:stab-DAE-pH`, conservative)**: unconstrained descriptor systems
are generically stabilizable iff conservative port-Hamiltonian systems are relative generically
stabilizable in `sigmaH`. -/
theorem cor52_stabilizability_equiv_H (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsGenericVS (stabilizableSet 𝕜 ℓ n m s) ↔
      IsRelGenericVS (stabilizableSetH 𝕜 ℓ n m s) (sigmaH 𝕜 ℓ n m) :=
  (isGenericVS_stabilizableSet_iff 𝕜 hℓ hn hm s).trans
    (isRelGenericVS_stabilizableSetH_iff 𝕜 hℓ hn hm s).symm

/-- **Repaired Corollary 5.2 (`Cor:stab-DAE-pH`, semi-dissipative)**: unconstrained descriptor
systems are generically stabilizable iff semi-dissipative port-Hamiltonian systems are relative
generically stabilizable in `sigmaSDH`. -/
theorem cor52_stabilizability_equiv_SDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsGenericVS (stabilizableSet 𝕜 ℓ n m s) ↔
      IsRelGenericVS (stabilizableSetSDH 𝕜 ℓ n m s) (sigmaSDH 𝕜 ℓ n m) :=
  (isGenericVS_stabilizableSet_iff 𝕜 hℓ hn hm s).trans
    (isRelGenericVS_stabilizableSetSDH_iff 𝕜 hℓ hn hm s).symm

/-- **Repaired Corollary 5.2 (`Cor:stab-DAE-pH`, strictly dissipative)**: unconstrained descriptor
systems are generically stabilizable iff strictly dissipative port-Hamiltonian systems are relative
generically stabilizable in `sigmaDH`. -/
theorem cor52_stabilizability_equiv_DH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (s : StabilizabilityConcept) :
    IsGenericVS (stabilizableSet 𝕜 ℓ n m s) ↔
      IsRelGenericVS (stabilizableSetDH 𝕜 ℓ n m s) (sigmaDH 𝕜 ℓ n m) :=
  (isGenericVS_stabilizableSet_iff 𝕜 hℓ hn hm s).trans
    (isRelGenericVS_stabilizableSetDH_iff 𝕜 hℓ hn hm s).symm

/-- **Erratum #4 Disproof (`Cor:stab-DAE-pH`, conservative)**: whenever `0 < ℓ`,
`stabilizableSetH 𝕜 ℓ n m s` is never Wonham-generic in ambient `ConservativePHTuple`. -/
theorem not_isGenericVS_stabilizableSetH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ)
    (s : StabilizabilityConcept) : ¬ IsGenericVS (stabilizableSetH 𝕜 ℓ n m s) := fun h ↦
  not_isGenericVS_sigmaH 𝕜 hℓ <| isRelGenericVS_univ_iff_isGenericVS.mp
    ((isRelGenericVS_univ_iff_isGenericVS.mpr h).mono fun _ hS ↦
      (mem_stabilizableSetH_iff.mp hS).1)

/-- **Erratum #4 Disproof (`Cor:stab-DAE-pH`, semi-dissipative)**: whenever `0 < ℓ`,
`stabilizableSetSDH 𝕜 ℓ n m s` is never Wonham-generic in ambient `DissipativePHTuple`. -/
theorem not_isGenericVS_stabilizableSetSDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ)
    (s : StabilizabilityConcept) : ¬ IsGenericVS (stabilizableSetSDH 𝕜 ℓ n m s) := fun h ↦
  not_isGenericVS_sigmaSDH 𝕜 hℓ <| isRelGenericVS_univ_iff_isGenericVS.mp
    ((isRelGenericVS_univ_iff_isGenericVS.mpr h).mono fun _ hS ↦
      (mem_stabilizableSetSDH_iff.mp hS).1)

/-- **Erratum #4 Disproof (`Cor:stab-DAE-pH`, strictly dissipative)**: whenever `0 < ℓ`,
`stabilizableSetDH 𝕜 ℓ n m s` is never Wonham-generic in ambient `DissipativePHTuple`. -/
theorem not_isGenericVS_stabilizableSetDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ)
    (s : StabilizabilityConcept) : ¬ IsGenericVS (stabilizableSetDH 𝕜 ℓ n m s) := fun h ↦
  not_isGenericVS_sigmaSDH 𝕜 hℓ <| isRelGenericVS_univ_iff_isGenericVS.mp
    ((isRelGenericVS_univ_iff_isGenericVS.mpr h).mono fun _ hS ↦
      sigmaDH_subset_sigmaSDH (mem_stabilizableSetDH_iff.mp hS).1)

/-- **Erratum #4 Counterexample (`Cor:stab-DAE-pH` at `(ℓ, n, m) = (1, 1, 1)`)**: under standard
Lean axioms, for every `s : StabilizabilityConcept`, conservative and (semi-)dissipative
port-Hamiltonian systems are NOT generically stabilizable (`¬ IsGenericVS`), even though both
relative generic stabilizability in `sigmaH`/`sigmaSDH`/`sigmaDH` AND generic stabilizability
of unconstrained systems in `DAETuple` hold, refuting the literal prose in `Cor:stab-DAE-pH`. -/
theorem exists_counterexample_cor52_literal (𝕜 : Type*) [RCLike 𝕜] (s : StabilizabilityConcept) :
    (sigmaH 𝕜 1 1 1).Nonempty ∧ (sigmaSDH 𝕜 1 1 1).Nonempty ∧ (sigmaDH 𝕜 1 1 1).Nonempty ∧
      ¬ IsGenericVS (stabilizableSetH 𝕜 1 1 1 s) ∧
      ¬ IsGenericVS (stabilizableSetSDH 𝕜 1 1 1 s) ∧
      ¬ IsGenericVS (stabilizableSetDH 𝕜 1 1 1 s) ∧
      IsRelGenericVS (stabilizableSetH 𝕜 1 1 1 s) (sigmaH 𝕜 1 1 1) ∧
      IsRelGenericVS (stabilizableSetSDH 𝕜 1 1 1 s) (sigmaSDH 𝕜 1 1 1) ∧
      IsRelGenericVS (stabilizableSetDH 𝕜 1 1 1 s) (sigmaDH 𝕜 1 1 1) ∧
      IsGenericVS (stabilizableSet 𝕜 1 1 1 s) := by
  have h1 : (0 : ℕ) < 1 := by decide
  have hdim : stabilizabilityDimCond s 1 1 1 := by cases s <;> simp
  refine ⟨sigmaH_nonempty 𝕜 1 1 1, sigmaSDH_nonempty 𝕜 1 1 1, sigmaDH_nonempty 𝕜 1 1 1,
    not_isGenericVS_stabilizableSetH 𝕜 h1 s, not_isGenericVS_stabilizableSetSDH 𝕜 h1 s,
    not_isGenericVS_stabilizableSetDH 𝕜 h1 s,
    (isRelGenericVS_stabilizableSetH_iff 𝕜 h1 h1 h1 s).mpr hdim,
    (isRelGenericVS_stabilizableSetSDH_iff 𝕜 h1 h1 h1 s).mpr hdim,
    (isRelGenericVS_stabilizableSetDH_iff 𝕜 h1 h1 h1 s).mpr hdim,
    (isGenericVS_stabilizableSet_iff 𝕜 h1 h1 h1 s).mpr hdim⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity of `stabilizableSet`, `stabilizableSetH`, `stabilizableSetSDH`, and
`stabilizableSetDH`: every `(1, 1, 1)` stabilizable-set instance is non-empty. -/
theorem stabilizableSets_nonempty_111 (𝕜 : Type*) [RCLike 𝕜] (s : StabilizabilityConcept) :
    (stabilizableSet 𝕜 1 1 1 s).Nonempty ∧ (stabilizableSetH 𝕜 1 1 1 s).Nonempty ∧
      (stabilizableSetSDH 𝕜 1 1 1 s).Nonempty ∧ (stabilizableSetDH 𝕜 1 1 1 s).Nonempty := by
  have hce := exists_counterexample_cor52_literal 𝕜 s
  have hda : IsRelGenericVS (stabilizableSet 𝕜 1 1 1 s) Set.univ :=
    isRelGenericVS_univ_iff_isGenericVS.mpr hce.2.2.2.2.2.2.2.2.2
  exact ⟨(hda.nonempty_inter Set.univ_nonempty).left,
    (hce.2.2.2.2.2.2.1.nonempty_inter hce.1).left,
    (hce.2.2.2.2.2.2.2.1.nonempty_inter hce.2.1).left,
    (hce.2.2.2.2.2.2.2.2.1.nonempty_inter hce.2.2.1).left⟩

/-- Explicit concrete `(1, 1, 1)` strictly dissipative port-Hamiltonian system `(1, 0, 1, 1, 1)`
simultaneously inhabiting `sigmaDH`, `controllableSetDH` for every `c`, and `stabilizableSetDH`
for every `s`. -/
theorem concrete_dissipative_ph_111_mem_sets (𝕜 : Type*) [RCLike 𝕜] :
    let S : DissipativePHTuple 𝕜 1 1 1 := (1, 0, 1, 1, 1)
    S ∈ sigmaDH 𝕜 1 1 1 ∧ (∀ c : ControllabilityConcept, S ∈ controllableSetDH 𝕜 1 1 1 c) ∧
      (∀ s : StabilizabilityConcept, S ∈ stabilizableSetDH 𝕜 1 1 1 s) := by
  intro S
  have hS_dh : S ∈ sigmaDH 𝕜 1 1 1 := by
    rw [mem_sigmaDH_iff]
    exact ⟨by simp, Matrix.PosDef.one, by simpa using Matrix.PosSemidef.one⟩
  let r0 : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)
  have hrkEB : (blockCols2 S.1 S.2.2.2.2).rank = 1 := by
    have h1 : (blockCols2 S.1 S.2.2.2.2).rank ≤ 1 := by
      simpa using (blockCols2 S.1 S.2.2.2.2).rank_le_card_height
    let c0 : Fin 1 ↪ Fin (1 + 1) :=
      ⟨Fin.castAdd 1, fun _ _ h ↦
        Fin.ext (by simp only [Fin.ext_iff, Fin.val_castAdd] at h; exact h)⟩
    have h2 : 1 ≤ (blockCols2 S.1 S.2.2.2.2).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨r0, c0, by
          rw [Matrix.det_fin_one]
          change (blockCols2 S.1 S.2.2.2.2) 0 (Fin.castAdd 1 (0 : Fin 1)) ≠ 0
          dsimp only [S]
          rw [blockCols2_apply_castAdd]
          simp⟩
    omega
  have hrkEAB : (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = 1 := by
    have h1 : (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank ≤ 1 := by
      simpa using (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank_le_card_height
    let c0 : Fin 1 ↪ Fin (1 + 1 + 1) :=
      ⟨fun i ↦ Fin.castAdd 1 (Fin.castAdd 1 i), fun _ _ h ↦
        Fin.ext (by simp only [Fin.ext_iff, Fin.val_castAdd] at h; exact h)⟩
    have h2 : 1 ≤ (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨r0, c0, by
          rw [Matrix.det_fin_one]
          change (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2) 0
            (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1))) ≠ 0
          dsimp only [S]
          rw [blockCols3_def, blockCols2_apply_castAdd, blockCols2_apply_castAdd]
          simp⟩
    omega
  have hpbh (z : ℂ) :
      (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z).rank = 1 := by
    have h1 : (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z).rank ≤ 1 := by
      simpa using (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1)
        S.2.2.2.2 z).rank_le_card_height
    let c0 : Fin 1 ↪ Fin (1 + 1) :=
      ⟨Fin.natAdd 1, fun _ _ h ↦ Fin.ext (by simp only [Fin.ext_iff, Fin.val_natAdd] at h; omega)⟩
    have h2 : 1 ≤ (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨r0, c0, by
          rw [Matrix.det_fin_one]
          change (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z) 0
            (Fin.natAdd 1 (0 : Fin 1)) ≠ 0
          dsimp only [S]
          rw [daePencilComplex_def, blockCols2_apply_natAdd]
          simp⟩
    omega
  have hrat :
      (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = 1 := by
    have h1 := rank_daePencilRatFunc_eq_min_of_rank_blockCols2 ((S.2.1 - S.2.2.1) * S.2.2.2.1)
      (by simpa using hrkEB)
    simpa using h1
  have hZ (Z : Matrix (Fin 1) (Fin (1 - S.1.rank)) 𝕜) (_ : IsKernelBasisMatrix S.1 Z) :
      (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2).rank = 1 := by
    have h1 : (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2).rank ≤ 1 := by
      simpa using (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z)
        S.2.2.2.2).rank_le_card_height
    let c0 : Fin 1 ↪ Fin (1 + (1 - S.1.rank) + 1) :=
      ⟨Fin.natAdd (1 + (1 - S.1.rank)), fun _ _ h ↦
        Fin.ext (by simp only [Fin.ext_iff, Fin.val_natAdd] at h; omega)⟩
    have h2 : 1 ≤ (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨r0, c0, by
          rw [Matrix.det_fin_one]
          change (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2) 0
            (Fin.natAdd (1 + (1 - S.1.rank)) (0 : Fin 1)) ≠ 0
          dsimp only [S]
          rw [blockCols3_def, blockCols2_apply_natAdd]
          simp⟩
    omega
  refine ⟨hS_dh, fun c ↦ ?_, fun s ↦ ?_⟩
  · rw [mem_controllableSetDH_iff]; refine ⟨hS_dh, ?_⟩
    cases c with
    | freelyInitializable =>
      rw [isDAEControllable_freelyInitializable, isFreelyInitializable_iff_rank]; omega
    | impulse =>
      rw [isDAEControllable_impulse, isImpulseControllable_iff_rank]
      intro Z hKZ; rw [hZ Z hKZ, hrkEAB]
    | behavioural =>
      rw [isDAEControllable_behavioural, isBehaviourallyControllable_iff_rank]
      intro z; rw [hpbh z, hrat]
    | complete =>
      rw [isDAEControllable_complete, isCompletelyControllable_iff_rank]
      refine ⟨by omega, fun z ↦ by rw [hpbh z, hrkEAB]⟩
    | strong =>
      rw [isDAEControllable_strong, isStronglyControllable_iff_rank]
      refine ⟨fun Z hKZ ↦ by rw [hZ Z hKZ, hrkEAB], fun z ↦ by rw [hpbh z, hrkEAB]⟩
  · rw [mem_stabilizableSetDH_iff]; refine ⟨hS_dh, ?_⟩
    cases s with
    | complete =>
      rw [isDAEStabilizable_complete, isCompletelyStabilizable_iff_rank]
      refine ⟨by omega, fun z _ ↦ by rw [hpbh z, hrkEAB]⟩
    | strong =>
      rw [isDAEStabilizable_strong, isStronglyStabilizable_iff_rank]
      refine ⟨fun Z hKZ ↦ by rw [hZ Z hKZ, hrkEAB], fun z _ ↦ by rw [hpbh z, hrkEAB]⟩
    | behavioural =>
      rw [isDAEStabilizable_behavioural, isBehaviourallyStabilizable_iff_rank]
      intro z _; rw [hpbh z, hrat]

end Papers.arxiv_2302_05156
