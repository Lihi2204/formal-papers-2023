module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Papers.arxiv_2301_11764.PartiallyAmbiguousCover

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Finite Identifiability in the Partially Ambiguous Setting

This module establishes generic finite identifiability of a homologous bead pair from six
unambiguous anchor beads under both noiseless and noisy power-law partial contact counts for all
negative rational exponents $\alpha < 0$, unconditional generic finiteness and the unique
identifiability conjecture for seven anchors at $\alpha = -2$, and general right-hand-side real and
complex cleared-denominator fiber finiteness for Cifuentes, Draisma, Henriksson, Korchmaros, and
Kubjas, *3D genome reconstruction from partially phased Hi-C data* (`arXiv:2301.11764v2`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.noiselessParamEquiv`, `Papers.arxiv_2301_11764.noisyParamEquiv`,
  `Papers.arxiv_2301_11764.sevenAnchorParamEquiv`,
  `Papers.arxiv_2301_11764.targetRealParamEquiv`: coordinate continuous linear equivalences on
  parameter spaces.
* `Papers.arxiv_2301_11764.realPartialContactLift`: lift of real non-coincident configurations to
  `ComplexPartialContactPoint α` via positive real powers.
* `Papers.arxiv_2301_11764.noiseless_finite_identifiability`,
  `Papers.arxiv_2301_11764.noiseless_totalized_finite_identifiability`,
  `Papers.arxiv_2301_11764.noiseless_finite_identifiability_nonvacuous`: generic finite
  identifiability on a subset of `NoiselessParamSpace` that is open and dense in both the Zariski
  and Euclidean topologies, for both guarded and totalized solution sets, with non-vacuity witness.
* `Papers.arxiv_2301_11764.sevenAnchorSolSet`,
  `Papers.arxiv_2301_11764.sevenAnchor_groundTruth_subset`,
  `Papers.arxiv_2301_11764.sevenAnchor_groundTruth_ncard_eq_two`,
  `Papers.arxiv_2301_11764.sevenAnchor_finite_identifiability`,
  `Papers.arxiv_2301_11764.SevenAnchorUniqueIdentifiabilityConjecture`,
  `Papers.arxiv_2301_11764.sevenAnchor_ncard_eq_two_of_conjecture`: seven-anchor rational system
  at $\alpha = -2$, unconditional generic finiteness, and the unique identifiability conjecture.
* `Papers.arxiv_2301_11764.noisy_finite_identifiability`,
  `Papers.arxiv_2301_11764.noisy_totalized_finite_identifiability`,
  `Papers.arxiv_2301_11764.noisy_finite_identifiability_nonvacuous`,
  `Papers.arxiv_2301_11764.general_rhs_finite_identifiability`,
  `Papers.arxiv_2301_11764.complex_neg_two_noncoincident_solSet_finite`: generic finite
  identifiability under noisy anchor positions and noisy contact counts, plus general-RHS real and
  complex cleared-denominator fiber finiteness.

## Source correspondence

* Section 3.2: `realPartialContactLift`, `noiseless_finite_identifiability`,
  `noiseless_totalized_finite_identifiability`, `noiseless_finite_identifiability_nonvacuous`.
* Section 3.2:
  `sevenAnchorSolSet`, `sevenAnchor_groundTruth_subset`, `sevenAnchor_groundTruth_ncard_eq_two`,
  `sevenAnchor_finite_identifiability`, `SevenAnchorUniqueIdentifiabilityConjecture`,
  `sevenAnchor_ncard_eq_two_of_conjecture`.
* Section 3.2: `noisy_finite_identifiability`,
  `noisy_totalized_finite_identifiability`, `noisy_finite_identifiability_nonvacuous`,
  `general_rhs_finite_identifiability`, `complex_neg_two_noncoincident_solSet_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11764

open scoped BigOperators
open Set MvPolynomial

/-! ### Coordinate charts and principal Zariski / Euclidean open dense subsets -/

/-- Index type `(Fin 7 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)` of the 27 real coordinates of
`SevenAnchorParamSpace`. -/
abbrev SevenBaseIdx : Type := (Fin 7 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)

/-- Continuous linear equivalence between `NoiselessParamSpace` and `BaseIdx → ℝ`. -/
noncomputable def noiselessParamEquiv : NoiselessParamSpace ≃L[ℝ] (BaseIdx → ℝ) where
  toFun p idx := match idx with
    | Sum.inl (i, c) => (p.1 i).ofLp c
    | Sum.inr (Sum.inl c) => p.2.1.ofLp c
    | Sum.inr (Sum.inr c) => p.2.2.ofLp c
  invFun f :=
    (fun i ↦ WithLp.toLp 2 (fun c ↦ f (Sum.inl (i, c))),
     WithLp.toLp 2 (fun c ↦ f (Sum.inr (Sum.inl c))),
     WithLp.toLp 2 (fun c ↦ f (Sum.inr (Sum.inr c))))
  left_inv p := by rcases p with ⟨t, x, y⟩; ext <;> rfl
  right_inv f := by ext (⟨i, c⟩ | c | c) <;> rfl
  map_add' _ _ := by ext (⟨i, c⟩ | c | c) <;> rfl
  map_smul' _ _ := by ext (⟨i, c⟩ | c | c) <;> rfl
  continuous_toFun := continuous_pi fun
    | Sum.inl (i, c) =>
        (PiLp.continuous_apply 2 _ c).comp ((continuous_apply i).comp continuous_fst)
    | Sum.inr (Sum.inl c) => (PiLp.continuous_apply 2 _ c).comp (continuous_fst.comp continuous_snd)
    | Sum.inr (Sum.inr c) => (PiLp.continuous_apply 2 _ c).comp (continuous_snd.comp continuous_snd)
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun _ ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
    (Continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)))

@[simp] theorem noiselessParamEquiv_inl (p : NoiselessParamSpace) (i : Fin 6) (c : Fin 3) :
    noiselessParamEquiv p (Sum.inl (i, c)) = (p.1 i).ofLp c := by rfl

@[simp] theorem noiselessParamEquiv_inr_inl (p : NoiselessParamSpace) (c : Fin 3) :
    noiselessParamEquiv p (Sum.inr (Sum.inl c)) = p.2.1.ofLp c := by rfl

@[simp] theorem noiselessParamEquiv_inr_inr (p : NoiselessParamSpace) (c : Fin 3) :
    noiselessParamEquiv p (Sum.inr (Sum.inr c)) = p.2.2.ofLp c := by rfl

/-- Continuous linear equivalence between `NoisyParamSpace` and `NoisyIdx → ℝ`. -/
noncomputable def noisyParamEquiv : NoisyParamSpace ≃L[ℝ] (NoisyIdx → ℝ) where
  toFun p idx := match idx with
    | Sum.inl (Sum.inl (i, c)) => (p.1 i).ofLp c
    | Sum.inl (Sum.inr (Sum.inl c)) => p.2.1.ofLp c
    | Sum.inl (Sum.inr (Sum.inr c)) => p.2.2.1.ofLp c
    | Sum.inr i => p.2.2.2 i
  invFun f :=
    (fun i ↦ WithLp.toLp 2 (fun c ↦ f (Sum.inl (Sum.inl (i, c)))),
     WithLp.toLp 2 (fun c ↦ f (Sum.inl (Sum.inr (Sum.inl c)))),
     WithLp.toLp 2 (fun c ↦ f (Sum.inl (Sum.inr (Sum.inr c)))),
     fun i ↦ f (Sum.inr i))
  left_inv p := by rcases p with ⟨t, x, y, ε⟩; ext <;> rfl
  right_inv f := by ext ((⟨i, c⟩ | c | c) | i) <;> rfl
  map_add' _ _ := by ext ((⟨i, c⟩ | c | c) | i) <;> rfl
  map_smul' _ _ := by ext ((⟨i, c⟩ | c | c) | i) <;> rfl
  continuous_toFun := continuous_pi fun
    | Sum.inl (Sum.inl (i, c)) =>
        (PiLp.continuous_apply 2 _ c).comp ((continuous_apply i).comp continuous_fst)
    | Sum.inl (Sum.inr (Sum.inl c)) =>
        (PiLp.continuous_apply 2 _ c).comp (continuous_fst.comp continuous_snd)
    | Sum.inl (Sum.inr (Sum.inr c)) =>
        (PiLp.continuous_apply 2 _ c).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
    | Sum.inr i =>
        (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun _ ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
    (Continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
      (Continuous.prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
        (continuous_pi fun _ ↦ continuous_apply _)))

@[simp] theorem noisyParamEquiv_inl_inl (p : NoisyParamSpace) (i : Fin 6) (c : Fin 3) :
    noisyParamEquiv p (Sum.inl (Sum.inl (i, c))) = (p.1 i).ofLp c := by rfl

@[simp] theorem noisyParamEquiv_inl_inr_inl (p : NoisyParamSpace) (c : Fin 3) :
    noisyParamEquiv p (Sum.inl (Sum.inr (Sum.inl c))) = p.2.1.ofLp c := by rfl

@[simp] theorem noisyParamEquiv_inl_inr_inr (p : NoisyParamSpace) (c : Fin 3) :
    noisyParamEquiv p (Sum.inl (Sum.inr (Sum.inr c))) = p.2.2.1.ofLp c := by rfl

@[simp] theorem noisyParamEquiv_inr (p : NoisyParamSpace) (i : Fin 6) :
    noisyParamEquiv p (Sum.inr i) = p.2.2.2 i := by rfl

/-- Continuous linear equivalence between `SevenAnchorParamSpace` and `SevenBaseIdx → ℝ`. -/
noncomputable def sevenAnchorParamEquiv : SevenAnchorParamSpace ≃L[ℝ] (SevenBaseIdx → ℝ) where
  toFun p idx := match idx with
    | Sum.inl (i, c) => (p.1 i).ofLp c
    | Sum.inr (Sum.inl c) => p.2.1.ofLp c
    | Sum.inr (Sum.inr c) => p.2.2.ofLp c
  invFun f :=
    (fun i ↦ WithLp.toLp 2 (fun c ↦ f (Sum.inl (i, c))),
     WithLp.toLp 2 (fun c ↦ f (Sum.inr (Sum.inl c))),
     WithLp.toLp 2 (fun c ↦ f (Sum.inr (Sum.inr c))))
  left_inv p := by rcases p with ⟨t, x, y⟩; ext <;> rfl
  right_inv f := by ext (⟨i, c⟩ | c | c) <;> rfl
  map_add' _ _ := by ext (⟨i, c⟩ | c | c) <;> rfl
  map_smul' _ _ := by ext (⟨i, c⟩ | c | c) <;> rfl
  continuous_toFun := continuous_pi fun
    | Sum.inl (i, c) =>
        (PiLp.continuous_apply 2 _ c).comp ((continuous_apply i).comp continuous_fst)
    | Sum.inr (Sum.inl c) => (PiLp.continuous_apply 2 _ c).comp (continuous_fst.comp continuous_snd)
    | Sum.inr (Sum.inr c) => (PiLp.continuous_apply 2 _ c).comp (continuous_snd.comp continuous_snd)
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun _ ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
    (Continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)))

@[simp] theorem sevenAnchorParamEquiv_inl (p : SevenAnchorParamSpace) (i : Fin 7) (c : Fin 3) :
    sevenAnchorParamEquiv p (Sum.inl (i, c)) = (p.1 i).ofLp c := by rfl

@[simp] theorem sevenAnchorParamEquiv_inr_inl (p : SevenAnchorParamSpace) (c : Fin 3) :
    sevenAnchorParamEquiv p (Sum.inr (Sum.inl c)) = p.2.1.ofLp c := by rfl

@[simp] theorem sevenAnchorParamEquiv_inr_inr (p : SevenAnchorParamSpace) (c : Fin 3) :
    sevenAnchorParamEquiv p (Sum.inr (Sum.inr c)) = p.2.2.ofLp c := by rfl

/-- Continuous linear equivalence between `(Fin 6 → Point3D) × (Fin 6 → ℝ)` and
`TargetIdx → ℝ`. -/
noncomputable def targetRealParamEquiv :
    ((Fin 6 → Point3D) × (Fin 6 → ℝ)) ≃L[ℝ] (TargetIdx → ℝ) where
  toFun p idx := match idx with
    | Sum.inl (i, c) => (p.1 i).ofLp c
    | Sum.inr i => p.2 i
  invFun f :=
    (fun i ↦ WithLp.toLp 2 (fun c ↦ f (Sum.inl (i, c))), fun i ↦ f (Sum.inr i))
  left_inv p := by rcases p with ⟨t, c⟩; ext <;> rfl
  right_inv f := by ext (⟨i, c⟩ | i) <;> rfl
  map_add' _ _ := by ext (⟨i, c⟩ | i) <;> rfl
  map_smul' _ _ := by ext (⟨i, c⟩ | i) <;> rfl
  continuous_toFun := continuous_pi fun
    | Sum.inl (i, c) =>
        (PiLp.continuous_apply 2 _ c).comp ((continuous_apply i).comp continuous_fst)
    | Sum.inr i => (continuous_apply i).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun _ ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
    (continuous_pi fun _ ↦ continuous_apply _)

@[simp] theorem targetRealParamEquiv_inl (p : (Fin 6 → Point3D) × (Fin 6 → ℝ)) (i : Fin 6)
    (c : Fin 3) : targetRealParamEquiv p (Sum.inl (i, c)) = (p.1 i).ofLp c := by rfl

@[simp] theorem targetRealParamEquiv_inr (p : (Fin 6 → Point3D) × (Fin 6 → ℝ)) (i : Fin 6) :
    targetRealParamEquiv p (Sum.inr i) = p.2 i := by rfl

private lemma continuous_eval_mvPoly {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ ↦ eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p s hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply s)

private lemma rename_ne_zero_of_leftInverse {σ τ : Type*} {f : σ → τ} (g : τ → σ)
    (hg : Function.LeftInverse g f) {P : MvPolynomial σ ℝ} (hP : P ≠ 0) :
    rename f P ≠ 0 := fun h0 ↦ hP <| by
  have hren : rename g (rename f P) = P := by
    rw [rename_rename, show g ∘ f = id from funext hg, rename_id]; rfl
  rw [← hren, h0, map_zero]

private lemma principalOpen_zariski_euclidean_props {V σ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [Finite σ]
    (e : V ≃L[ℝ] (σ → ℝ)) {P : MvPolynomial σ ℝ} (hP : P ≠ 0) :
    let U : Set V := {v | eval (e v) P ≠ 0}
    @IsOpen V (Module.zariskiTopology ℝ V) U ∧
    @Dense V (Module.zariskiTopology ℝ V) U ∧
    IsOpen U ∧ Dense U ∧ U.Nonempty := by
  classical
  cases nonempty_fintype σ
  let W : Set (σ → ℝ) := {x | eval x P ≠ 0}
  have hW_zopen : @IsOpen (σ → ℝ) (Module.zariskiTopology ℝ (σ → ℝ)) W := by
    simpa [W] using Module.isOpen_zariski_principal (Pi.basisFun ℝ σ) P
  have hW_ne : W.Nonempty := by
    simpa [W] using Module.nonempty_principal_of_ne_zero (Pi.basisFun ℝ σ) hP
  have hU_zopen : @IsOpen V (Module.zariskiTopology ℝ V) (e ⁻¹' W) :=
    @IsOpen.preimage V (σ → ℝ) (Module.zariskiTopology ℝ V)
      (Module.zariskiTopology ℝ (σ → ℝ)) e.toLinearMap
      (LinearMap.continuous_zariski e.toLinearMap) W hW_zopen
  have hU_ne : (e ⁻¹' W).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hW_ne
    exact ⟨e.symm x₀, by simpa [W] using hx₀⟩
  have hU_zdense : @Dense V (Module.zariskiTopology ℝ V) (e ⁻¹' W) :=
    Module.dense_of_isOpen_zariski hU_zopen hU_ne
  have hU_eopen : IsOpen (e ⁻¹' W) :=
    isOpen_compl_singleton.preimage ((continuous_eval_mvPoly P).comp e.continuous)
  have hU_edense : Dense (e ⁻¹' W) := by
    rw [dense_iff_inter_open]
    intro G hG_open ⟨v₀, hv₀⟩
    let O : Set (σ → ℝ) := e.toHomeomorph '' G
    have hO_open : IsOpen O := e.toHomeomorph.isOpenMap G hG_open
    have hO_ne : (interior O).Nonempty := by
      rw [hO_open.interior_eq]; exact ⟨e v₀, v₀, hv₀, rfl⟩
    have hOW : (O ∩ W).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      refine hP (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hO_ne fun x hxO ↦ ?_)
      by_contra hx0
      have hmem : x ∈ O ∩ W := ⟨hxO, hx0⟩
      rw [h_empty] at hmem; exact hmem
    obtain ⟨_, ⟨v, hvG, rfl⟩, hvW⟩ := hOW
    exact ⟨v, hvG, hvW⟩
  exact ⟨hU_zopen, hU_zdense, hU_eopen, hU_edense, hU_ne⟩

/-! ### Real-power lift to the complex branched cover -/

private noncomputable def realCoverCoord (α : ℚ) (t : Fin 6 → Point3D) (x y : Point3D) :
    CoverIdx → ℂ
  | Sum.inl (Sum.inl (i, c)) => (((t i).ofLp c : ℝ) : ℂ)
  | Sum.inl (Sum.inr (Sum.inl c)) => ((x.ofLp c : ℝ) : ℂ)
  | Sum.inl (Sum.inr (Sum.inr c)) => ((y.ofLp c : ℝ) : ℂ)
  | Sum.inr (Sum.inl i) => ((‖x - t i‖ ^ (α : ℝ) : ℝ) : ℂ)
  | Sum.inr (Sum.inr i) => ((‖y - t i‖ ^ (α : ℝ) : ℝ) : ℂ)

private lemma real_norm_sq_pow_mul_rpow_pow {α : ℚ} (hα : α < 0) {d : ℝ} (hd : 0 < d) :
    (((d ^ 2 : ℝ) : ℂ) ^ alphaNum α) * (((d ^ (α : ℝ) : ℝ) : ℂ) ^ alphaDen α) = 1 := by
  have hn : 0 < alphaDen α := alphaDen_pos α
  have hreal : (d ^ 2) ^ alphaNum α * (d ^ (α : ℝ)) ^ alphaDen α = 1 := by
    rw [← pow_mul, ← Real.rpow_natCast d (2 * alphaNum α), ← Real.rpow_natCast (d ^ (α : ℝ)),
      ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    have hrat : (α : ℝ) / 2 = -(alphaNum α : ℝ) / (alphaDen α : ℝ) := by
      exact_mod_cast alpha_div_two_eq_neg_ratio hα
    have hnR : (alphaDen α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hexp : ((2 * alphaNum α : ℕ) : ℝ) + (α : ℝ) * (alphaDen α : ℝ) = 0 := by
      rw [div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hnR] at hrat
      push_cast; linarith
    rw [hexp, Real.rpow_zero]
  exact_mod_cast hreal

/-- Lift of a real non-coincident tuple `(t, x, y)` to a point on `ComplexPartialContactPoint α`
using the positive real powers `‖x - t_i‖^α` and `‖y - t_i‖^α`. -/
noncomputable def realPartialContactLift {α : ℚ} (hα : α < 0) (t : Fin 6 → Point3D)
    (x y : Point3D) (hxy : ∀ i : Fin 6, x ≠ t i ∧ y ≠ t i) : ComplexPartialContactPoint α where
  coord := realCoverCoord α t x y
  mem_coverIdeal := (forall_mem_coverIdeal_eval_eq_zero_iff _).mpr fun i ↦ by
    have hqx : eval (fun b ↦ realCoverCoord α t x y (Sum.inl b)) (quadricXPoly i) =
        ((‖x - t i‖ ^ 2 : ℝ) : ℂ) := by
      rw [eval_quadricXPoly, ← quadricC_real_eq_norm_sq (x - t i)]
      congr 1; ext c; simp [realCoverCoord]
    have hqy : eval (fun b ↦ realCoverCoord α t x y (Sum.inl b)) (quadricYPoly i) =
        ((‖y - t i‖ ^ 2 : ℝ) : ℂ) := by
      rw [eval_quadricYPoly, ← quadricC_real_eq_norm_sq (y - t i)]
      congr 1; ext c; simp [realCoverCoord]
    rw [hqx, hqy]
    exact ⟨real_norm_sq_pow_mul_rpow_pow hα (norm_sub_pos_iff.mpr (hxy i).1),
      real_norm_sq_pow_mul_rpow_pow hα (norm_sub_pos_iff.mpr (hxy i).2)⟩

private def realTargetToComplex (t : Fin 6 → Point3D) (c : Fin 6 → ℝ) : TargetIdx → ℂ
  | Sum.inl (i, d) => (((t i).ofLp d : ℝ) : ℂ)
  | Sum.inr i => (c i : ℂ)

private lemma partialContactSolSet_finite_of_eval_targetLeadProd_ne_zero {α : ℚ} (hα : α < 0)
    {t : Fin 6 → Point3D} {c : Fin 6 → ℝ}
    (htc : eval (realTargetToComplex t c) (targetLeadProd hα) ≠ 0) :
    (partialContactSolSet α t c).Finite := by
  let f : partialContactSolSet α t c → complexPartialContactFiber α (realTargetToComplex t c) :=
    fun ⟨⟨x, y⟩, hmem⟩ ↦
      let h := mem_partialContactSolSet_iff.mp hmem
      ⟨realPartialContactLift hα t x y h.1, mem_complexPartialContactFiber_iff.mpr <| by
        ext (⟨i, d⟩ | i)
        · simp [realPartialContactLift, realCoverCoord, realTargetToComplex]
        · simp only [complexContactImage_inr, realPartialContactLift, realCoverCoord,
            realTargetToComplex, ← Complex.ofReal_add, h.2 i]⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hfeq
    have hc := congrArg (fun z ↦ z.1.coord) hfeq
    apply Subtype.ext; refine Prod.ext (PiLp.ext fun d ↦ ?_) (PiLp.ext fun d ↦ ?_)
    · exact Complex.ofReal_injective (congrFun hc (Sum.inl (Sum.inr (Sum.inl d))))
    · exact Complex.ofReal_injective (congrFun hc (Sum.inl (Sum.inr (Sum.inr d))))
  have hfin_fib : Finite (complexPartialContactFiber α (realTargetToComplex t c)) :=
    (complexPartialContactFiber_finite_of_eval_ne_zero hα htc).to_subtype
  exact Set.finite_coe_iff.mp (@Finite.of_injective _ _ hfin_fib f hf_inj)

/-! ### Anchor-tetrahedron non-degeneracy and totalized boundary finiteness -/

private def tetraQuadruples : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter fun q ↦ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

private lemma mem_tetraQuadruples_iff {q : Fin 6 × Fin 6 × Fin 6 × Fin 6} :
    q ∈ tetraQuadruples ↔ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  simp [tetraQuadruples]

attribute [local irreducible] tetraQuadruples

private noncomputable def tetraDetPoly (i₀ i₁ i₂ i₃ : Fin 6) : MvPolynomial (Fin 6 × Fin 3) ℝ :=
  (Matrix.of fun (r : Fin 3) (c : Fin 3) ↦ X (![i₁, i₂, i₃] r, c) - X (i₀, c)).det

private noncomputable def anchorTetraProdPoly : MvPolynomial (Fin 6 × Fin 3) ℝ :=
  ∏ q ∈ tetraQuadruples, tetraDetPoly q.1 q.2.1 q.2.2.1 q.2.2.2

private lemma anchorTetraProdPoly_ne_zero : anchorTetraProdPoly ≠ 0 := by
  let mCurve : Fin 6 × Fin 3 → ℝ := fun ⟨i, c⟩ ↦ (i.1 : ℝ) ^ (c.1 + 1)
  suffices hev : eval mCurve anchorTetraProdPoly ≠ 0 from
    fun h0 ↦ hev (by rw [h0, map_zero])
  rw [anchorTetraProdPoly, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun ⟨i₀, i₁, i₂, i₃⟩ hq ↦ ?_
  obtain ⟨h01, h12, h23⟩ := mem_tetraQuadruples_iff.mp hq
  rw [tetraDetPoly, RingHom.map_det, Matrix.det_fin_three]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, eval_X, mCurve,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two]
  set a : ℝ := (i₀.1 : ℝ)
  set b : ℝ := (i₁.1 : ℝ)
  set c : ℝ := (i₂.1 : ℝ)
  set d : ℝ := (i₃.1 : ℝ)
  have hab : 0 < b - a := sub_pos.mpr (Nat.cast_lt.mpr h01)
  have hac : 0 < c - a := sub_pos.mpr (Nat.cast_lt.mpr (h01.trans h12))
  have had : 0 < d - a := sub_pos.mpr (Nat.cast_lt.mpr ((h01.trans h12).trans h23))
  have hbc : 0 < c - b := sub_pos.mpr (Nat.cast_lt.mpr h12)
  have hbd : 0 < d - b := sub_pos.mpr (Nat.cast_lt.mpr (h12.trans h23))
  have hcd : 0 < d - c := sub_pos.mpr (Nat.cast_lt.mpr h23)
  have hvand_pos : 0 < (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) := by positivity
  intro h0
  have hv0 : (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) = 0 := by
    linear_combination h0
  exact hvand_pos.ne' hv0

private lemma eq_of_norm_sq_eq_on_tetra {t : Fin 6 → Point3D}
    (htet : eval (fun ic : Fin 6 × Fin 3 ↦ (t ic.1).ofLp ic.2) anchorTetraProdPoly ≠ 0)
    {i₀ i₁ i₂ i₃ : Fin 6} (hq : i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃) {y₁ y₂ : Point3D}
    (hd0 : ‖y₁ - t i₀‖ ^ 2 = ‖y₂ - t i₀‖ ^ 2) (hd1 : ‖y₁ - t i₁‖ ^ 2 = ‖y₂ - t i₁‖ ^ 2)
    (hd2 : ‖y₁ - t i₂‖ ^ 2 = ‖y₂ - t i₂‖ ^ 2) (hd3 : ‖y₁ - t i₃‖ ^ 2 = ‖y₂ - t i₃‖ ^ 2) :
    y₁ = y₂ := by
  have hdet_ne : eval (fun ic : Fin 6 × Fin 3 ↦ (t ic.1).ofLp ic.2)
      (tetraDetPoly i₀ i₁ i₂ i₃) ≠ 0 := fun h0 ↦ htet <| by
    rw [anchorTetraProdPoly, map_prod]
    apply Finset.prod_eq_zero ((@mem_tetraQuadruples_iff (i₀, i₁, i₂, i₃)).mpr hq)
    exact h0
  clear htet
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r c ↦ (t (![i₁, i₂, i₃] r)).ofLp c - (t i₀).ofLp c
  have hM_det : M.det ≠ 0 := by
    have hmat : (eval fun ic : Fin 6 × Fin 3 ↦ (t ic.1).ofLp ic.2).mapMatrix
        (Matrix.of fun (r : Fin 3) (c : Fin 3) ↦ X (![i₁, i₂, i₃] r, c) - X (i₀, c)) = M := by
      ext r c; simp [M]
    rwa [tetraDetPoly, RingHom.map_det, hmat] at hdet_ne
  have hmul0 : M.mulVec (y₁.ofLp - y₂.ofLp) = 0 := by
    have hnorm (z u : Point3D) : ‖z - u‖ ^ 2 =
        (z.ofLp 0 - u.ofLp 0) ^ 2 + (z.ofLp 1 - u.ofLp 1) ^ 2 + (z.ofLp 2 - u.ofLp 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
    rw [hnorm, hnorm] at hd0 hd1 hd2 hd3
    refine funext fun r ↦ ?_
    match r with
    | 0 =>
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.sub_apply,
        Pi.zero_apply, Matrix.cons_val_zero]
      linear_combination (hd0 - hd1) / 2
    | 1 =>
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.sub_apply,
        Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (hd0 - hd2) / 2
    | 2 =>
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.sub_apply,
        Pi.zero_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (hd0 - hd3) / 2
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM_det)
  have hsub0 : y₁.ofLp - y₂.ofLp = 0 :=
    Matrix.mulVec_injective_of_isUnit hunit (by rw [hmul0, Matrix.mulVec_zero])
  exact PiLp.ext fun c ↦ sub_eq_zero.mp (congrFun hsub0 c)

attribute [local irreducible] anchorTetraProdPoly

private lemma exists_four_other_anchors (i₀ : Fin 6) :
    ∃ j₀ j₁ j₂ j₃ : Fin 6, (j₀ < j₁ ∧ j₁ < j₂ ∧ j₂ < j₃) ∧
      j₀ ≠ i₀ ∧ j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₃ ≠ i₀ := by
  fin_cases i₀
  · exact ⟨1, 2, 3, 4, by decide⟩
  · exact ⟨0, 2, 3, 4, by decide⟩
  · exact ⟨0, 1, 3, 4, by decide⟩
  · exact ⟨0, 1, 2, 4, by decide⟩
  · exact ⟨0, 1, 2, 3, by decide⟩
  · exact ⟨0, 1, 2, 3, by decide⟩

private lemma totalized_finite_of_guarded_finite {α : ℚ} (hα : α < 0)
    {t : Fin 6 → Point3D} {c : Fin 6 → ℝ}
    (htet : eval (fun ic : Fin 6 × Fin 3 ↦ (t ic.1).ofLp ic.2) anchorTetraProdPoly ≠ 0)
    (hfin : (partialContactSolSet α t c).Finite) :
    (totalizedPartialContactSolSet α t c).Finite := by
  let S_both : Set (Point3D × Point3D) := Set.range t ×ˢ Set.range t
  let S_left (i₀ : Fin 6) : Set (Point3D × Point3D) :=
    {xy ∈ totalizedPartialContactSolSet α t c | xy.1 = t i₀ ∧ ∀ j, xy.2 ≠ t j}
  let S_right (j₀ : Fin 6) : Set (Point3D × Point3D) :=
    {xy ∈ totalizedPartialContactSolSet α t c | xy.2 = t j₀ ∧ ∀ i, xy.1 ≠ t i}
  have hleft_sub (i₀ : Fin 6) : (S_left i₀).Subsingleton := by
    rintro ⟨x₁, y₁⟩ ⟨hsol₁, rfl, hy₁⟩ ⟨x₂, y₂⟩ ⟨hsol₂, hx₂, hy₂⟩
    dsimp only at hx₂; subst hx₂
    refine Prod.ext rfl ?_
    have hnorm_eq (j : Fin 6) : ‖y₁ - t j‖ ^ 2 = ‖y₂ - t j‖ ^ 2 := by
      have heq_rpow : ‖y₁ - t j‖ ^ (α : ℝ) = ‖y₂ - t j‖ ^ (α : ℝ) := by
        linarith [mem_totalizedPartialContactSolSet_iff.mp hsol₁ j,
          mem_totalizedPartialContactSolSet_iff.mp hsol₂ j]
      have hd₁ : 0 ≤ ‖y₁ - t j‖ := norm_nonneg _
      have hd₂ : 0 ≤ ‖y₂ - t j‖ := norm_nonneg _
      have hα_ne : (α : ℝ) ≠ 0 := (Rat.cast_lt_zero.mpr hα).ne
      have hinj : (‖y₁ - t j‖ ^ (α : ℝ)) ^ (α : ℝ)⁻¹ =
          (‖y₂ - t j‖ ^ (α : ℝ)) ^ (α : ℝ)⁻¹ :=
        congrArg (fun r : ℝ ↦ r ^ (α : ℝ)⁻¹) heq_rpow
      rw [← Real.rpow_mul hd₁, ← Real.rpow_mul hd₂, mul_inv_cancel₀ hα_ne, Real.rpow_one,
        Real.rpow_one] at hinj
      rw [hinj]
    obtain ⟨j₀, j₁, j₂, j₃, hlt, _, _, _, _⟩ := exists_four_other_anchors i₀
    exact eq_of_norm_sq_eq_on_tetra htet hlt (hnorm_eq j₀) (hnorm_eq j₁)
      (hnorm_eq j₂) (hnorm_eq j₃)
  have hright_fin (j₀ : Fin 6) : (S_right j₀).Finite := by
    have hsub : S_right j₀ ⊆ Prod.swap '' S_left j₀ := by
      rintro ⟨x, y⟩ ⟨hsol, rfl, hx⟩
      exact ⟨(t j₀, x), ⟨totalizedPartialContactSolSet_swap.mpr hsol, rfl, hx⟩, rfl⟩
    exact ((hleft_sub j₀).finite.image Prod.swap).subset hsub
  have hcov : totalizedPartialContactSolSet α t c ⊆
      partialContactSolSet α t c ∪ S_both ∪ (⋃ i₀, S_left i₀) ∪ (⋃ j₀, S_right j₀) := by
    rintro ⟨x, y⟩ hsol
    by_cases hguard : ∀ i, x ≠ t i ∧ y ≠ t i
    · exact Or.inl (Or.inl (Or.inl
        (mem_partialContactSolSet_iff.mpr ⟨hguard, mem_totalizedPartialContactSolSet_iff.mp hsol⟩)))
    · by_cases hx : ∃ i, x = t i
      · by_cases hy : ∃ j, y = t j
        · obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
          exact Or.inl (Or.inl (Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩))
        · push Not at hy; obtain ⟨i₀, rfl⟩ := hx
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i₀, hsol, rfl, hy⟩))
      · push Not at hx
        have hy : ∃ j, y = t j := by
          by_contra hny; push Not at hny; exact hguard fun i ↦ ⟨hx i, hny i⟩
        obtain ⟨j₀, rfl⟩ := hy
        exact Or.inr (Set.mem_iUnion.mpr ⟨j₀, hsol, rfl, hx⟩)
  exact (((hfin.union ((Set.finite_range t).prod (Set.finite_range t))).union
    (Set.finite_iUnion fun i₀ ↦ (hleft_sub i₀).finite)).union
    (Set.finite_iUnion hright_fin)).subset hcov

/-! ### Non-coincidence and distinctness polynomials on BaseIdx -/

private def anchorPairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private noncomputable def anchorPairwiseDistPoly : MvPolynomial (Fin 6 × Fin 3) ℝ :=
  ∏ p ∈ anchorPairs, ∑ c : Fin 3, (X (p.1, c) - X (p.2, c)) ^ 2

private lemma sq_sum_Poly_ne_zero {σ : Type*} {a b : Fin 3 → σ}
    (hab : a 0 ≠ b 0) : (∑ c : Fin 3, (X (a c) - X (b c) : MvPolynomial σ ℝ) ^ 2) ≠ 0 := by
  classical
  let pt : σ → ℝ := fun s ↦ if s = a 0 then 1 else 0
  suffices hev : eval pt (∑ c : Fin 3, (X (a c) - X (b c) : MvPolynomial σ ℝ) ^ 2) ≠ 0 from
    fun h0 ↦ hev (by rw [h0, map_zero])
  rw [map_sum, Fin.sum_univ_three]
  simp only [map_pow, map_sub, eval_X]
  have h0_val : (pt (a 0) - pt (b 0)) ^ 2 = 1 := by simp [pt, hab.symm]
  have h1_nn : 0 ≤ (pt (a 1) - pt (b 1)) ^ 2 := sq_nonneg _
  have h2_nn : 0 ≤ (pt (a 2) - pt (b 2)) ^ 2 := sq_nonneg _
  linarith

private lemma anchorPairwiseDistPoly_ne_zero : anchorPairwiseDistPoly ≠ 0 := by
  rw [anchorPairwiseDistPoly]
  exact Finset.prod_ne_zero_iff.mpr fun ⟨i, j⟩ hp ↦
    sq_sum_Poly_ne_zero fun heq ↦
      ((Finset.mem_filter.mp hp).2.ne (Prod.mk.inj heq).1)

private lemma injective_anchors_of_pairwiseDist {t : Fin 6 → Point3D}
    (hdist : eval (fun ic : Fin 6 × Fin 3 ↦ (t ic.1).ofLp ic.2) anchorPairwiseDistPoly ≠ 0) :
    Function.Injective t := by
  rw [anchorPairwiseDistPoly, map_prod] at hdist
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hmem : (i, j) ∈ anchorPairs := by simp [anchorPairs, hlt]
  have hp_ne := (Finset.prod_ne_zero_iff.mp hdist) (i, j) hmem
  exact hp_ne (by simp [hij])

attribute [local irreducible] anchorPairwiseDistPoly

private noncomputable def realCollisionBasePoly : MvPolynomial BaseIdx ℝ :=
  (X (Sum.inr (Sum.inl 0)) - X (Sum.inr (Sum.inr 0))) *
    (∏ i : Fin 6,
      (∑ c : Fin 3, (X (Sum.inr (Sum.inl c)) - X (Sum.inl (i, c))) ^ 2) *
        (∑ c : Fin 3, (X (Sum.inr (Sum.inr c)) - X (Sum.inl (i, c))) ^ 2)) *
    rename Sum.inl anchorPairwiseDistPoly *
    rename Sum.inl anchorTetraProdPoly

private lemma realCollisionBasePoly_ne_zero : realCollisionBasePoly ≠ 0 := by
  have hxy : (X (Sum.inr (Sum.inl 0)) - X (Sum.inr (Sum.inr 0)) : MvPolynomial BaseIdx ℝ) ≠ 0 := by
    let pt : BaseIdx → ℝ := fun s ↦ if s = Sum.inr (Sum.inl 0) then 1 else 0
    intro h0
    have hev := congrArg (eval pt) h0
    simp [pt] at hev
  have hprod : (∏ i : Fin 6,
      (∑ c : Fin 3, (X (Sum.inr (Sum.inl c)) - X (Sum.inl (i, c)) : MvPolynomial BaseIdx ℝ) ^ 2) *
        (∑ c : Fin 3, (X (Sum.inr (Sum.inr c)) - X (Sum.inl (i, c))) ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (sq_sum_Poly_ne_zero (by simp)) (sq_sum_Poly_ne_zero (by simp))
  let proj : BaseIdx → Fin 6 × Fin 3 := fun | Sum.inl s => s | Sum.inr _ => (0, 0)
  have hpair : rename (R := ℝ) (@Sum.inl (Fin 6 × Fin 3) (Fin 3 ⊕ Fin 3))
      anchorPairwiseDistPoly ≠ 0 :=
    rename_ne_zero_of_leftInverse proj (fun _ ↦ rfl) anchorPairwiseDistPoly_ne_zero
  have htet : rename (R := ℝ) (@Sum.inl (Fin 6 × Fin 3) (Fin 3 ⊕ Fin 3))
      anchorTetraProdPoly ≠ 0 :=
    rename_ne_zero_of_leftInverse proj (fun _ ↦ rfl) anchorTetraProdPoly_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hxy hprod) hpair) htet

private lemma realCollisionBasePoly_props {p : NoiselessParamSpace}
    (hp : eval (noiselessParamEquiv p) realCollisionBasePoly ≠ 0) :
    Function.Injective p.1 ∧ p.2.1 ≠ p.2.2 ∧
      (∀ i : Fin 6, p.2.1 ≠ p.1 i ∧ p.2.2 ≠ p.1 i) ∧
      eval (fun ic : Fin 6 × Fin 3 ↦ (p.1 ic.1).ofLp ic.2) anchorTetraProdPoly ≠ 0 := by
  rw [realCollisionBasePoly] at hp
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hp
  obtain ⟨⟨⟨hxy0, hprod⟩, hpair⟩, htet⟩ := hp
  rw [eval_rename] at hpair htet
  have hinj : Function.Injective p.1 := injective_anchors_of_pairwiseDist hpair
  have hx_ne_y : p.2.1 ≠ p.2.2 := fun heq ↦ hxy0 (by simp [heq])
  have hguard : ∀ i : Fin 6, p.2.1 ≠ p.1 i ∧ p.2.2 ≠ p.1 i := fun i ↦ by
    rw [map_prod] at hprod
    have hi := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    rw [map_mul] at hi
    exact ⟨fun hx ↦ (mul_ne_zero_iff.mp hi).1 (by simp [hx]),
      fun hy ↦ (mul_ne_zero_iff.mp hi).2 (by simp [hy])⟩
  exact ⟨hinj, hx_ne_y, hguard, htet⟩

attribute [local irreducible] realCollisionBasePoly

/-! ### Generic finite identifiability in the noiseless partially ambiguous setting -/

private noncomputable def noiselessGenPoly {α : ℚ} (hα : α < 0) : MvPolynomial BaseIdx ℝ :=
  realCollisionBasePoly *
    nonzeroRealSlicePoly (exists_noisy_and_noiseless_leadNormPoly hα).choose_spec.choose

private lemma noiselessGenPoly_ne_zero {α : ℚ} (hα : α < 0) : noiselessGenPoly hα ≠ 0 :=
  mul_ne_zero realCollisionBasePoly_ne_zero
    (nonzeroRealSlicePoly_spec
      (exists_noisy_and_noiseless_leadNormPoly hα).choose_spec.choose_spec.1).1

private lemma noiselessGenPoly_props {α : ℚ} (hα : α < 0) {p : NoiselessParamSpace}
    (hp : eval (noiselessParamEquiv p) (noiselessGenPoly hα) ≠ 0) :
    Function.Injective p.1 ∧ p.2.1 ≠ p.2.2 ∧
      (∀ i : Fin 6, p.2.1 ≠ p.1 i ∧ p.2.2 ≠ p.1 i) ∧
      (p.2.1, p.2.2) ∈ partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2) ∧
      (p.2.2, p.2.1) ∈ partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2) ∧
      (partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2)).Finite ∧
      (totalizedPartialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2)).Finite := by
  rw [noiselessGenPoly, map_mul] at hp
  obtain ⟨hcol, hslice⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hinj, hx_ne_y, hguard, htet⟩ := realCollisionBasePoly_props hcol
  let hEx := exists_noisy_and_noiseless_leadNormPoly hα
  obtain ⟨hP_nl_ne, _, hspec0, hlead⟩ := hEx.choose_spec.choose_spec
  have hC_ne : eval (fun b ↦ (noiselessParamEquiv p b : ℂ)) hEx.choose_spec.choose ≠ 0 :=
    (nonzeroRealSlicePoly_spec hP_nl_ne).2 (noiselessParamEquiv p) hslice
  let pt := realPartialContactLift hα p.1 p.2.1 p.2.2 hguard
  have hbase_eq : pt.base = fun b ↦ (noiselessParamEquiv p b : ℂ) := by
    ext (⟨i, c⟩ | c | c) <;> simp [pt, realPartialContactLift, realCoverCoord]
  have hnoisy0_ne : eval (fun idx : NoisyIdx ↦
      match idx with | Sum.inl b' => pt.base b' | Sum.inr _ => 0) hEx.choose ≠ 0 :=
    fun h0 ↦ hC_ne ((congrArg (fun f ↦ eval f hEx.choose_spec.choose) hbase_eq).symm.trans
      ((hspec0 pt.base).symm.trans h0))
  have htarget_ne := hlead pt 0 hnoisy0_ne
  have hg_eq : (fun u : TargetIdx ↦ match u with
      | Sum.inl tc => pt.base (Sum.inl tc)
      | Sum.inr i => complexContactImage pt (Sum.inr i) + (0 : Fin 6 → ℂ) i) =
      realTargetToComplex p.1 (noiselessContactVec α p.1 p.2.1 p.2.2) := by
    ext (⟨i, d⟩ | i) <;> simp [pt, realPartialContactLift, realCoverCoord, realTargetToComplex]
  have htarget_ne' :
      eval (realTargetToComplex p.1 (noiselessContactVec α p.1 p.2.1 p.2.2))
        (targetLeadProd hα) ≠ 0 :=
    fun h0 ↦ htarget_ne ((congrArg (fun f ↦ eval f (targetLeadProd hα)) hg_eq).trans h0)
  have hfin := partialContactSolSet_finite_of_eval_targetLeadProd_ne_zero hα htarget_ne'
  have htot_fin := totalized_finite_of_guarded_finite hα htet hfin
  have hmem1 : (p.2.1, p.2.2) ∈
      partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2) :=
    mem_partialContactSolSet_iff.mpr ⟨hguard, fun i ↦ (noiselessContactVec_apply α _ _ _ i).symm⟩
  exact ⟨hinj, hx_ne_y, hguard, hmem1, partialContactSolSet_swap.mpr hmem1, hfin, htot_fin⟩

attribute [local irreducible] noiselessGenPoly

/-- Generic finite identifiability in the noiseless partially ambiguous setting: for every negative
rational exponent `α < 0`, there exists a subset `U ⊆ NoiselessParamSpace` that is open and dense
in both the Zariski topology and the Euclidean topology (and nonempty) such that for every
`(tStar, xStar, yStar) ∈ U`, the anchors are pairwise distinct, `xStar ≠ yStar`, neither bead
coincides with any anchor, both `(xStar, yStar)` and `(yStar, xStar)` belong to
`partialContactSolSet α tStar (noiselessContactVec α tStar xStar yStar)`, and both the guarded and
totalized solution sets are finite. -/
theorem noiseless_finite_identifiability (α : ℚ) (hα : α < 0) :
    ∃ U : Set NoiselessParamSpace,
      @IsOpen NoiselessParamSpace (Module.zariskiTopology ℝ NoiselessParamSpace) U ∧
      @Dense NoiselessParamSpace (Module.zariskiTopology ℝ NoiselessParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U, Function.Injective p.1 ∧ p.2.1 ≠ p.2.2 ∧
        (∀ i : Fin 6, p.2.1 ≠ p.1 i ∧ p.2.2 ≠ p.1 i) ∧
        (p.2.1, p.2.2) ∈ partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2) ∧
        (p.2.2, p.2.1) ∈ partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2) ∧
        (partialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2)).Finite ∧
        (totalizedPartialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2)).Finite := by
  obtain ⟨hz_open, hz_dense, he_open, he_dense, hne⟩ :=
    principalOpen_zariski_euclidean_props noiselessParamEquiv (noiselessGenPoly_ne_zero hα)
  exact ⟨{p | eval (noiselessParamEquiv p) (noiselessGenPoly hα) ≠ 0},
    hz_open, hz_dense, he_open, he_dense, hne, fun _ hp ↦ noiselessGenPoly_props hα hp⟩

/-- Standalone generic finiteness of the totalized six-anchor solution set
`totalizedPartialContactSolSet` in the noiseless partially ambiguous setting for `α < 0`. -/
theorem noiseless_totalized_finite_identifiability (α : ℚ) (hα : α < 0) :
    ∃ U : Set NoiselessParamSpace,
      @IsOpen NoiselessParamSpace (Module.zariskiTopology ℝ NoiselessParamSpace) U ∧
      @Dense NoiselessParamSpace (Module.zariskiTopology ℝ NoiselessParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U,
        (totalizedPartialContactSolSet α p.1 (noiselessContactVec α p.1 p.2.1 p.2.2)).Finite := by
  obtain ⟨U, hz_open, hz_dense, he_open, he_dense, hne, hU⟩ :=
    noiseless_finite_identifiability α hα
  exact ⟨U, hz_open, hz_dense, he_open, he_dense, hne, fun p hp ↦ (hU p hp).2.2.2.2.2.2⟩

/-- Non-vacuity witness for `noiseless_finite_identifiability`: for every `α < 0`, there exist six
pairwise distinct anchors `tStar` and distinct homologous bead positions `xStar ≠ yStar` avoiding
all anchors such that `partialContactSolSet α tStar (noiselessContactVec α tStar xStar yStar)` is
finite and contains at least two distinct solutions (`2 ≤ ncard`). -/
theorem noiseless_finite_identifiability_nonvacuous (α : ℚ) (hα : α < 0) :
    ∃ (tStar : Fin 6 → Point3D) (xStar yStar : Point3D),
      Function.Injective tStar ∧ xStar ≠ yStar ∧
      (∀ i : Fin 6, xStar ≠ tStar i ∧ yStar ≠ tStar i) ∧
      (partialContactSolSet α tStar (noiselessContactVec α tStar xStar yStar)).Finite ∧
      2 ≤ (partialContactSolSet α tStar (noiselessContactVec α tStar xStar yStar)).ncard := by
  obtain ⟨U, _, _, _, _, ⟨⟨tStar, xStar, yStar⟩, hp⟩, hU⟩ :=
    noiseless_finite_identifiability α hα
  obtain ⟨hinj, hx_ne_y, hguard, hmem1, hmem2, hfin, _⟩ := hU _ hp
  have hsub : ({(xStar, yStar), (yStar, xStar)} : Set (Point3D × Point3D)) ⊆
      partialContactSolSet α tStar (noiselessContactVec α tStar xStar yStar) := by
    rintro _ (rfl | rfl) <;> assumption
  have hpair_ne : (xStar, yStar) ≠ (yStar, xStar) := fun h ↦ hx_ne_y (Prod.mk.inj h).1
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hpair_ne] at hle
  exact ⟨tStar, xStar, yStar, hinj, hx_ne_y, hguard, hfin, hle⟩

/-! ### Seven unambiguous anchors at exponent -2 and the unique identifiability conjecture -/

/-- Guarded solution set of the seven-anchor rational partial contact system at exponent `-2`:
`(‖tStar k - x‖^2)⁻¹ + (‖tStar k - y‖^2)⁻¹ = (‖tStar k - xStar‖^2)⁻¹ + (‖tStar k - yStar‖^2)⁻¹`
on the non-coincident locus `x ≠ tStar k ∧ y ≠ tStar k` for all `k : Fin 7`. -/
def sevenAnchorSolSet (tStar : Fin 7 → Point3D) (xStar yStar : Point3D) :
    Set (Point3D × Point3D) :=
  {xy | (∀ k : Fin 7, xy.1 ≠ tStar k ∧ xy.2 ≠ tStar k) ∧
    ∀ k : Fin 7, (‖tStar k - xy.1‖ ^ 2)⁻¹ + (‖tStar k - xy.2‖ ^ 2)⁻¹ =
      (‖tStar k - xStar‖ ^ 2)⁻¹ + (‖tStar k - yStar‖ ^ 2)⁻¹}

theorem sevenAnchorSolSet_def (tStar : Fin 7 → Point3D) (xStar yStar : Point3D) :
    sevenAnchorSolSet tStar xStar yStar =
      {xy | (∀ k : Fin 7, xy.1 ≠ tStar k ∧ xy.2 ≠ tStar k) ∧
        ∀ k : Fin 7, (‖tStar k - xy.1‖ ^ 2)⁻¹ + (‖tStar k - xy.2‖ ^ 2)⁻¹ =
          (‖tStar k - xStar‖ ^ 2)⁻¹ + (‖tStar k - yStar‖ ^ 2)⁻¹} := by rfl

@[simp, grind =] theorem mem_sevenAnchorSolSet_iff {tStar : Fin 7 → Point3D}
    {xStar yStar : Point3D} {xy : Point3D × Point3D} :
    xy ∈ sevenAnchorSolSet tStar xStar yStar ↔
      (∀ k : Fin 7, xy.1 ≠ tStar k ∧ xy.2 ≠ tStar k) ∧
        ∀ k : Fin 7, (‖tStar k - xy.1‖ ^ 2)⁻¹ + (‖tStar k - xy.2‖ ^ 2)⁻¹ =
          (‖tStar k - xStar‖ ^ 2)⁻¹ + (‖tStar k - yStar‖ ^ 2)⁻¹ := by rfl

/-- Homolog-swap symmetry of `sevenAnchorSolSet`. -/
theorem sevenAnchorSolSet_swap {tStar : Fin 7 → Point3D} {xStar yStar x y : Point3D} :
    (y, x) ∈ sevenAnchorSolSet tStar xStar yStar ↔
      (x, y) ∈ sevenAnchorSolSet tStar xStar yStar := by
  simp only [mem_sevenAnchorSolSet_iff, and_comm, add_comm]

/-- Both `(xStar, yStar)` and `(yStar, xStar)` belong to `sevenAnchorSolSet tStar xStar yStar`
whenever neither true bead coincides with any of the seven anchors. -/
theorem sevenAnchor_groundTruth_subset {tStar : Fin 7 → Point3D} {xStar yStar : Point3D}
    (hxy : ∀ k : Fin 7, xStar ≠ tStar k ∧ yStar ≠ tStar k) :
    ({(xStar, yStar), (yStar, xStar)} : Set (Point3D × Point3D)) ⊆
      sevenAnchorSolSet tStar xStar yStar := by
  rintro _ (rfl | rfl)
  · exact ⟨hxy, fun _ ↦ rfl⟩
  · exact ⟨fun k ↦ ⟨(hxy k).2, (hxy k).1⟩, fun _ ↦ add_comm _ _⟩

/-- Cardinality of the ground-truth pair `{(xStar, yStar), (yStar, xStar)}` is `2` whenever
`xStar ≠ yStar`. -/
theorem sevenAnchor_groundTruth_ncard_eq_two {xStar yStar : Point3D} (hne : xStar ≠ yStar) :
    ({(xStar, yStar), (yStar, xStar)} : Set (Point3D × Point3D)).ncard = 2 :=
  Set.ncard_pair fun h ↦ hne (Prod.mk.inj h).1

private def castSevenBase : BaseIdx → SevenBaseIdx
  | Sum.inl (i, c) => Sum.inl (Fin.castSucc i, c)
  | Sum.inr u => Sum.inr u

private def uncastSevenBase : SevenBaseIdx → BaseIdx
  | Sum.inl (k, c) => Sum.inl (⟨min k.1 5, by omega⟩, c)
  | Sum.inr u => Sum.inr u

private lemma leftInverse_uncastSevenBase :
    Function.LeftInverse uncastSevenBase castSevenBase := by
  rintro (⟨i, c⟩ | u)
  · simp [uncastSevenBase, castSevenBase, Nat.min_eq_left (Nat.lt_succ_iff.mp i.2)]
  · rfl

/-- Unconditional generic finiteness of `sevenAnchorSolSet` on a Zariski-open dense and
Euclidean-open dense nonempty subset of `SevenAnchorParamSpace`. -/
theorem sevenAnchor_finite_identifiability :
    ∃ U : Set SevenAnchorParamSpace,
      @IsOpen SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) U ∧
      @Dense SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U, Function.Injective p.1 ∧ p.2.1 ≠ p.2.2 ∧
        (∀ k : Fin 7, p.2.1 ≠ p.1 k ∧ p.2.2 ≠ p.1 k) ∧
        (sevenAnchorSolSet p.1 p.2.1 p.2.2).Finite ∧
        2 ≤ (sevenAnchorSolSet p.1 p.2.1 p.2.2).ncard := by
  have hneg2 : (-2 : ℚ) < 0 := by norm_num
  let P_six : MvPolynomial SevenBaseIdx ℝ := rename castSevenBase (noiselessGenPoly hneg2)
  let P_last : MvPolynomial SevenBaseIdx ℝ :=
    (∑ c : Fin 3, (X (Sum.inr (Sum.inl c)) - X (Sum.inl (6, c))) ^ 2) *
      (∑ c : Fin 3, (X (Sum.inr (Sum.inr c)) - X (Sum.inl (6, c))) ^ 2) *
      ∏ i : Fin 6, ∑ c : Fin 3, (X (Sum.inl (Fin.castSucc i, c)) - X (Sum.inl (6, c))) ^ 2
  have hPsix_ne : P_six ≠ 0 :=
    rename_ne_zero_of_leftInverse uncastSevenBase leftInverse_uncastSevenBase
      (noiselessGenPoly_ne_zero hneg2)
  have hPlast_ne : P_last ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (sq_sum_Poly_ne_zero (by simp))
      (sq_sum_Poly_ne_zero (by simp))) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    exact sq_sum_Poly_ne_zero (by simp [Fin.ext_iff]; have := i.2; omega)
  obtain ⟨hz_open, hz_dense, he_open, he_dense, hne⟩ :=
    principalOpen_zariski_euclidean_props sevenAnchorParamEquiv (mul_ne_zero hPsix_ne hPlast_ne)
  refine ⟨{p | eval (sevenAnchorParamEquiv p) (P_six * P_last) ≠ 0},
    hz_open, hz_dense, he_open, he_dense, hne, fun p hp ↦ ?_⟩
  change eval (sevenAnchorParamEquiv p) (P_six * P_last) ≠ 0 at hp
  rw [map_mul] at hp
  obtain ⟨hsix, hlast⟩ := mul_ne_zero_iff.mp hp
  let p6 : NoiselessParamSpace := (fun i ↦ p.1 (Fin.castSucc i), p.2.1, p.2.2)
  have hev6 : eval (noiselessParamEquiv p6) (noiselessGenPoly hneg2) ≠ 0 := by
    have heq : sevenAnchorParamEquiv p ∘ castSevenBase = noiselessParamEquiv p6 := by
      ext (⟨i, c⟩ | c | c) <;> rfl
    dsimp only [P_six] at hsix
    rwa [eval_rename, heq] at hsix
  obtain ⟨hinj6, hx_ne_y, hguard6, _, _, hfin6, _⟩ := noiselessGenPoly_props hneg2 hev6
  simp only [P_last, map_mul, ne_eq, mul_eq_zero, not_or] at hlast
  obtain ⟨⟨hx6, hy6⟩, hdist6⟩ := hlast
  rw [map_prod] at hdist6
  have hguard7 : ∀ k : Fin 7, p.2.1 ≠ p.1 k ∧ p.2.2 ≠ p.1 k := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ hguard6 i) k
    exact ⟨fun hx ↦ hx6 (by simp [Fin.last, hx]),
      fun hy ↦ hy6 (by simp [Fin.last, hy])⟩
  have hinj7 : Function.Injective p.1 := by
    intro k₁ k₂
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) k₁
    · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂ hk ↦ ?_) k₂
      exfalso
      have hi := (Finset.prod_ne_zero_iff.mp hdist6) i₂ (Finset.mem_univ i₂)
      have hk6 : p.1 6 = p.1 i₂.castSucc := hk
      exact hi (by simp [hk6])
    · refine Fin.lastCases (fun hk ↦ ?_) (fun i₂ hk ↦ congrArg Fin.castSucc (hinj6 hk)) k₂
      exfalso
      have hi := (Finset.prod_ne_zero_iff.mp hdist6) i₁ (Finset.mem_univ i₁)
      have hk6 : p.1 i₁.castSucc = p.1 6 := hk
      exact hi (by simp [hk6])
  have hrpow_inv (r : ℝ) : r ^ ((-2 : ℚ) : ℝ) = (r ^ 2)⁻¹ := by
    rw [show ((-2 : ℚ) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    simp [sq]
  have hsub_six : sevenAnchorSolSet p.1 p.2.1 p.2.2 ⊆
      partialContactSolSet (-2) p6.1 (noiselessContactVec (-2) p6.1 p.2.1 p.2.2) := by
    rintro ⟨x, y⟩ ⟨hg, heq⟩
    refine mem_partialContactSolSet_iff.mpr ⟨fun i ↦ hg (Fin.castSucc i), fun i ↦ ?_⟩
    simp only [noiselessContactVec_apply, hrpow_inv]
    simpa [norm_sub_rev] using heq (Fin.castSucc i)
  have hfin7 : (sevenAnchorSolSet p.1 p.2.1 p.2.2).Finite := hfin6.subset hsub_six
  have hle := Set.ncard_le_ncard (sevenAnchor_groundTruth_subset hguard7) hfin7
  rw [sevenAnchor_groundTruth_ncard_eq_two hx_ne_y] at hle
  exact ⟨hinj7, hx_ne_y, hguard7, hfin7, hle⟩

/-- Conjecture that for a Zariski-open dense set of seven anchor positions and distinct homologous
bead positions `(tStar, xStar, yStar) ∈ SevenAnchorParamSpace`, the seven-anchor rational partial
contact system at exponent `-2` has precisely the two solutions `(xStar, yStar)` and
`(yStar, xStar)`. -/
def SevenAnchorUniqueIdentifiabilityConjecture : Prop :=
  ∃ U : Set SevenAnchorParamSpace,
    @IsOpen SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) U ∧
    @Dense SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) U ∧
    U.Nonempty ∧
    ∀ p ∈ U, p.2.1 ≠ p.2.2 ∧
      sevenAnchorSolSet p.1 p.2.1 p.2.2 = {(p.2.1, p.2.2), (p.2.2, p.2.1)}

theorem sevenAnchorUniqueIdentifiabilityConjecture_def :
    SevenAnchorUniqueIdentifiabilityConjecture ↔
      ∃ U : Set SevenAnchorParamSpace,
        @IsOpen SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) U ∧
        @Dense SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) U ∧
        U.Nonempty ∧
        ∀ p ∈ U, p.2.1 ≠ p.2.2 ∧
          sevenAnchorSolSet p.1 p.2.1 p.2.2 = {(p.2.1, p.2.2), (p.2.2, p.2.1)} := by rfl

/-- Conditional consequence of `SevenAnchorUniqueIdentifiabilityConjecture`: on a nonempty
Zariski-open dense subset of `SevenAnchorParamSpace` with pairwise distinct anchors, the solution
set `sevenAnchorSolSet` has cardinality exactly `2`. -/
theorem sevenAnchor_ncard_eq_two_of_conjecture
    (hConj : SevenAnchorUniqueIdentifiabilityConjecture) :
    ∃ W : Set SevenAnchorParamSpace,
      @IsOpen SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) W ∧
      @Dense SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace) W ∧
      W.Nonempty ∧
      ∀ p ∈ W, Function.Injective p.1 ∧ p.2.1 ≠ p.2.2 ∧
        (sevenAnchorSolSet p.1 p.2.1 p.2.2).ncard = 2 := by
  obtain ⟨U₁, hU₁_open, _, hU₁_ne, hU₁⟩ := hConj
  obtain ⟨U₂, hU₂_open, _, _, _, hU₂_ne, hU₂⟩ := sevenAnchor_finite_identifiability
  have hW_open : @IsOpen SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace)
      (U₁ ∩ U₂) :=
    @IsOpen.inter _ (Module.zariskiTopology ℝ SevenAnchorParamSpace) _ _ hU₁_open hU₂_open
  have hW_ne : (U₁ ∩ U₂).Nonempty :=
    Module.nonempty_inter_of_isOpen_zariski hU₁_open hU₂_open hU₁_ne hU₂_ne
  have hW_dense : @Dense SevenAnchorParamSpace (Module.zariskiTopology ℝ SevenAnchorParamSpace)
      (U₁ ∩ U₂) :=
    Module.dense_of_isOpen_zariski hW_open hW_ne
  refine ⟨U₁ ∩ U₂, hW_open, hW_dense, hW_ne, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  obtain ⟨hx_ne_y, hset⟩ := hU₁ p hp₁
  refine ⟨(hU₂ p hp₂).1, hx_ne_y, ?_⟩
  rw [hset, sevenAnchor_groundTruth_ncard_eq_two hx_ne_y]

/-! ### Generic finite identifiability under noisy contacts and general right-hand sides -/

private noncomputable def noisyGenPoly {α : ℚ} (hα : α < 0) : MvPolynomial NoisyIdx ℝ :=
  rename Sum.inl realCollisionBasePoly *
    nonzeroRealSlicePoly (exists_noisy_and_noiseless_leadNormPoly hα).choose

private lemma noisyGenPoly_ne_zero {α : ℚ} (hα : α < 0) : noisyGenPoly hα ≠ 0 :=
  mul_ne_zero
    (rename_ne_zero_of_leftInverse (fun | Sum.inl b => b | Sum.inr _ => Sum.inl (0, 0))
      (fun _ ↦ rfl) realCollisionBasePoly_ne_zero)
    (nonzeroRealSlicePoly_spec
      (exists_noisy_and_noiseless_leadNormPoly hα).choose_spec.choose_spec.2.1).1

private lemma noisyGenPoly_props {α : ℚ} (hα : α < 0) {p : NoisyParamSpace}
    (hp : eval (noisyParamEquiv p) (noisyGenPoly hα) ≠ 0) :
    Function.Injective p.1 ∧ p.2.1 ≠ p.2.2.1 ∧
      (∀ i : Fin 6, p.2.1 ≠ p.1 i ∧ p.2.2.1 ≠ p.1 i) ∧
      (partialContactSolSet α p.1 (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2)).Finite ∧
      (totalizedPartialContactSolSet α p.1
        (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2)).Finite := by
  rw [noisyGenPoly, map_mul, eval_rename] at hp
  obtain ⟨hcol, hslice⟩ := mul_ne_zero_iff.mp hp
  let p0 : NoiselessParamSpace := (p.1, p.2.1, p.2.2.1)
  have heq0 : noisyParamEquiv p ∘ Sum.inl = noiselessParamEquiv p0 := by
    ext (⟨i, c⟩ | c | c) <;> rfl
  rw [heq0] at hcol
  obtain ⟨hinj, hx_ne_y, hguard, htet⟩ := realCollisionBasePoly_props hcol
  let hEx := exists_noisy_and_noiseless_leadNormPoly hα
  obtain ⟨_, hP_noisy_ne, _, hlead⟩ := hEx.choose_spec.choose_spec
  have hC_ne : eval (fun idx ↦ (noisyParamEquiv p idx : ℂ)) hEx.choose ≠ 0 :=
    (nonzeroRealSlicePoly_spec hP_noisy_ne).2 (noisyParamEquiv p) hslice
  let pt := realPartialContactLift hα p.1 p.2.1 p.2.2.1 hguard
  let e : Fin 6 → ℂ := fun i ↦ (p.2.2.2 i : ℂ)
  have hf_eq : (fun idx : NoisyIdx ↦
      match idx with | Sum.inl b => pt.base b | Sum.inr i => e i) =
      fun idx ↦ (noisyParamEquiv p idx : ℂ) := by
    ext ((⟨i, c⟩ | c | c) | i) <;> simp [pt, e, realPartialContactLift, realCoverCoord]
  have hC_ne' : eval (fun idx : NoisyIdx ↦
      match idx with | Sum.inl b => pt.base b | Sum.inr i => e i) hEx.choose ≠ 0 :=
    fun h0 ↦ hC_ne ((congrArg (fun f ↦ eval f hEx.choose) hf_eq).symm.trans h0)
  have htarget_ne := hlead pt e hC_ne'
  have hg_eq : (fun u : TargetIdx ↦ match u with
      | Sum.inl tc => pt.base (Sum.inl tc)
      | Sum.inr i => complexContactImage pt (Sum.inr i) + e i) =
      realTargetToComplex p.1 (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    ext (⟨i, d⟩ | i) <;> simp [pt, e, realPartialContactLift, realCoverCoord, realTargetToComplex]
  have htarget_ne' :
      eval (realTargetToComplex p.1 (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2))
        (targetLeadProd hα) ≠ 0 :=
    fun h0 ↦ htarget_ne ((congrArg (fun f ↦ eval f (targetLeadProd hα)) hg_eq).trans h0)
  have hfin := partialContactSolSet_finite_of_eval_targetLeadProd_ne_zero hα htarget_ne'
  exact ⟨hinj, hx_ne_y, hguard, hfin, totalized_finite_of_guarded_finite hα htet hfin⟩

attribute [local irreducible] noisyGenPoly

/-- Generic finite identifiability under noisy anchor positions and noisy contact counts: for every
negative rational exponent `α < 0`, there exists a subset `U ⊆ NoisyParamSpace` that is open and
dense in both the Zariski topology and the Euclidean topology (and nonempty) such that for every
`(t, xStar, yStar, eps) ∈ U`, both the guarded and totalized partial contact solution sets for
`noisyContactVec α t xStar yStar eps` are finite. -/
theorem noisy_finite_identifiability (α : ℚ) (hα : α < 0) :
    ∃ U : Set NoisyParamSpace,
      @IsOpen NoisyParamSpace (Module.zariskiTopology ℝ NoisyParamSpace) U ∧
      @Dense NoisyParamSpace (Module.zariskiTopology ℝ NoisyParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U, Function.Injective p.1 ∧ p.2.1 ≠ p.2.2.1 ∧
        (∀ i : Fin 6, p.2.1 ≠ p.1 i ∧ p.2.2.1 ≠ p.1 i) ∧
        (partialContactSolSet α p.1 (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2)).Finite ∧
        (totalizedPartialContactSolSet α p.1
          (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2)).Finite := by
  obtain ⟨hz_open, hz_dense, he_open, he_dense, hne⟩ :=
    principalOpen_zariski_euclidean_props noisyParamEquiv (noisyGenPoly_ne_zero hα)
  exact ⟨{p | eval (noisyParamEquiv p) (noisyGenPoly hα) ≠ 0},
    hz_open, hz_dense, he_open, he_dense, hne, fun _ hp ↦ noisyGenPoly_props hα hp⟩

/-- Standalone generic finiteness of `totalizedPartialContactSolSet` under noisy anchor estimates
and noisy contact counts for `α < 0`. -/
theorem noisy_totalized_finite_identifiability (α : ℚ) (hα : α < 0) :
    ∃ U : Set NoisyParamSpace,
      @IsOpen NoisyParamSpace (Module.zariskiTopology ℝ NoisyParamSpace) U ∧
      @Dense NoisyParamSpace (Module.zariskiTopology ℝ NoisyParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U,
        (totalizedPartialContactSolSet α p.1
          (noisyContactVec α p.1 p.2.1 p.2.2.1 p.2.2.2)).Finite := by
  obtain ⟨U, hz_open, hz_dense, he_open, he_dense, hne, hU⟩ := noisy_finite_identifiability α hα
  exact ⟨U, hz_open, hz_dense, he_open, he_dense, hne, fun p hp ↦ (hU p hp).2.2.2.2⟩

/-- Non-vacuity witness for `noisy_finite_identifiability`: for every `α < 0`, there exist six
pairwise distinct anchors `t`, distinct bead positions `xStar ≠ yStar`, and strictly nonzero noise
components `∀ i, eps i ≠ 0` for which both the guarded and totalized noisy solution sets are
finite. -/
theorem noisy_finite_identifiability_nonvacuous (α : ℚ) (hα : α < 0) :
    ∃ (t : Fin 6 → Point3D) (xStar yStar : Point3D) (eps : Fin 6 → ℝ),
      Function.Injective t ∧ xStar ≠ yStar ∧ (∀ i : Fin 6, eps i ≠ 0) ∧
      (partialContactSolSet α t (noisyContactVec α t xStar yStar eps)).Finite ∧
      (totalizedPartialContactSolSet α t (noisyContactVec α t xStar yStar eps)).Finite := by
  let P_eps : MvPolynomial NoisyIdx ℝ := ∏ i : Fin 6, X (Sum.inr i)
  have hPeps_ne : P_eps ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero (Sum.inr i)
  obtain ⟨_, _, _, _, ⟨⟨t, xStar, yStar, eps⟩, hp⟩⟩ :=
    principalOpen_zariski_euclidean_props noisyParamEquiv
      (mul_ne_zero (noisyGenPoly_ne_zero hα) hPeps_ne)
  change eval (noisyParamEquiv (t, xStar, yStar, eps)) (noisyGenPoly hα * P_eps) ≠ 0 at hp
  rw [map_mul] at hp
  obtain ⟨hgen, heps⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hinj, hx_ne_y, _, hfin, htot_fin⟩ := noisyGenPoly_props hα hgen
  rw [map_prod] at heps
  exact ⟨t, xStar, yStar, eps, hinj, hx_ne_y,
    fun i ↦ by simpa using (Finset.prod_ne_zero_iff.mp heps) i (Finset.mem_univ i),
    hfin, htot_fin⟩

/-- Generic finiteness for general right-hand-side contact vectors: for every `α < 0`, there exists
a subset `U ⊆ (Fin 6 → Point3D) × (Fin 6 → ℝ)` that is open and dense in both the Zariski topology
and the Euclidean topology (and nonempty) such that for every `(t, c) ∈ U`, `t` is injective and
both `partialContactSolSet α t c` and `totalizedPartialContactSolSet α t c` are finite. -/
theorem general_rhs_finite_identifiability (α : ℚ) (hα : α < 0) :
    ∃ U : Set ((Fin 6 → Point3D) × (Fin 6 → ℝ)),
      @IsOpen ((Fin 6 → Point3D) × (Fin 6 → ℝ))
        (Module.zariskiTopology ℝ ((Fin 6 → Point3D) × (Fin 6 → ℝ))) U ∧
      @Dense ((Fin 6 → Point3D) × (Fin 6 → ℝ))
        (Module.zariskiTopology ℝ ((Fin 6 → Point3D) × (Fin 6 → ℝ))) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ tc ∈ U, Function.Injective tc.1 ∧
        (partialContactSolSet α tc.1 tc.2).Finite ∧
        (totalizedPartialContactSolSet α tc.1 tc.2).Finite := by
  let P_t : MvPolynomial TargetIdx ℝ :=
    rename Sum.inl (anchorPairwiseDistPoly * anchorTetraProdPoly) *
      nonzeroRealSlicePoly (targetLeadProd hα)
  have hPt_ne : P_t ≠ 0 :=
    mul_ne_zero
      (rename_ne_zero_of_leftInverse (fun | Sum.inl s => s | Sum.inr _ => (0, 0))
        (fun _ ↦ rfl) (mul_ne_zero anchorPairwiseDistPoly_ne_zero anchorTetraProdPoly_ne_zero))
      (nonzeroRealSlicePoly_spec (targetLeadProd_ne_zero hα)).1
  obtain ⟨hz_open, hz_dense, he_open, he_dense, hne⟩ :=
    principalOpen_zariski_euclidean_props targetRealParamEquiv hPt_ne
  refine ⟨{tc | eval (targetRealParamEquiv tc) P_t ≠ 0},
    hz_open, hz_dense, he_open, he_dense, hne, fun tc htc ↦ ?_⟩
  change eval (targetRealParamEquiv tc) P_t ≠ 0 at htc
  dsimp only [P_t] at htc
  rw [map_mul, eval_rename, map_mul] at htc
  obtain ⟨hanc, hslice⟩ := mul_ne_zero_iff.mp htc
  obtain ⟨hpair, htet⟩ := mul_ne_zero_iff.mp hanc
  have hinj : Function.Injective tc.1 := injective_anchors_of_pairwiseDist hpair
  have hC_ne : eval (fun u ↦ (targetRealParamEquiv tc u : ℂ)) (targetLeadProd hα) ≠ 0 :=
    (nonzeroRealSlicePoly_spec (targetLeadProd_ne_zero hα)).2 (targetRealParamEquiv tc) hslice
  have heqC : (fun u ↦ (targetRealParamEquiv tc u : ℂ)) = realTargetToComplex tc.1 tc.2 := by
    ext (⟨i, d⟩ | i) <;> rfl
  rw [heqC] at hC_ne
  have hfin := partialContactSolSet_finite_of_eval_targetLeadProd_ne_zero hα hC_ne
  exact ⟨hinj, hfin, totalized_finite_of_guarded_finite hα htet hfin⟩

/-- Finiteness of the complex non-coincident cleared-denominator six-anchor solution set at
exponent `-2` whenever `(t, c)` avoids the vanishing locus of `targetLeadProd`. -/
theorem complex_neg_two_noncoincident_solSet_finite (t : Fin 6 → Fin 3 → ℂ) (c : Fin 6 → ℂ)
    (htc : eval (fun u : TargetIdx ↦ match u with
      | Sum.inl (i, d) => t i d
      | Sum.inr i => c i) (targetLeadProd (α := -2) (by norm_num)) ≠ 0) :
    {xy : (Fin 3 → ℂ) × (Fin 3 → ℂ) |
      (∀ k : Fin 6, quadricC (xy.1 - t k) ≠ 0 ∧ quadricC (xy.2 - t k) ≠ 0) ∧
      ∀ k : Fin 6, quadricC (xy.1 - t k) + quadricC (xy.2 - t k) =
        c k * quadricC (xy.1 - t k) * quadricC (xy.2 - t k)}.Finite := by
  have hneg2 : (-2 : ℚ) < 0 := by norm_num
  let tc : TargetIdx → ℂ := fun u ↦ match u with
    | Sum.inl (i, d) => t i d
    | Sum.inr i => c i
  let S := {xy : (Fin 3 → ℂ) × (Fin 3 → ℂ) |
    (∀ k : Fin 6, quadricC (xy.1 - t k) ≠ 0 ∧ quadricC (xy.2 - t k) ≠ 0) ∧
    ∀ k : Fin 6, quadricC (xy.1 - t k) + quadricC (xy.2 - t k) =
      c k * quadricC (xy.1 - t k) * quadricC (xy.2 - t k)}
  let liftPt : S → complexPartialContactFiber (-2) tc := fun ⟨⟨x, y⟩, hguard, heq⟩ ↦ by
    let crd : CoverIdx → ℂ
      | Sum.inl (Sum.inl (k, d)) => t k d
      | Sum.inl (Sum.inr (Sum.inl d)) => x d
      | Sum.inl (Sum.inr (Sum.inr d)) => y d
      | Sum.inr (Sum.inl k) => (quadricC (x - t k))⁻¹
      | Sum.inr (Sum.inr k) => (quadricC (y - t k))⁻¹
    refine ⟨⟨crd, (forall_mem_coverIdeal_eval_eq_zero_iff crd).mpr fun k ↦ ?_⟩,
      mem_complexPartialContactFiber_iff.mpr ?_⟩
    · rw [alphaNum_neg_two, alphaDen_neg_two, pow_one, pow_one, pow_one, pow_one,
        eval_quadricXPoly, eval_quadricYPoly]
      have hqx : quadricC (fun d ↦ crd (Sum.inl (Sum.inr (Sum.inl d))) -
          crd (Sum.inl (Sum.inl (k, d)))) = quadricC (x - t k) := rfl
      have hqy : quadricC (fun d ↦ crd (Sum.inl (Sum.inr (Sum.inr d))) -
          crd (Sum.inl (Sum.inl (k, d)))) = quadricC (y - t k) := rfl
      rw [hqx, hqy]
      exact ⟨mul_inv_cancel₀ (hguard k).1, mul_inv_cancel₀ (hguard k).2⟩
    · ext (⟨k, d⟩ | k)
      · simp [crd, tc]
      · simp only [complexContactImage_inr, crd, tc]
        have hqx := (hguard k).1
        have hqy := (hguard k).2
        rw [inv_add_inv hqx hqy, div_eq_iff (mul_ne_zero hqx hqy)]
        linear_combination heq k
  have hlift_inj : Function.Injective liftPt := by
    rintro ⟨⟨x₁, y₁⟩, _⟩ ⟨⟨x₂, y₂⟩, _⟩ hfeq
    have hc := congrArg (fun z ↦ z.1.coord) hfeq
    apply Subtype.ext; refine Prod.ext (funext fun d ↦ ?_) (funext fun d ↦ ?_)
    · exact congrFun hc (Sum.inl (Sum.inr (Sum.inl d)))
    · exact congrFun hc (Sum.inl (Sum.inr (Sum.inr d)))
  have hfin_fib : Finite (complexPartialContactFiber (-2) tc) :=
    (complexPartialContactFiber_finite_of_eval_ne_zero hneg2 htc).to_subtype
  exact Set.finite_coe_iff.mp (@Finite.of_injective _ _ hfin_fib liftPt hlift_inj)

end Papers.arxiv_2301_11764
