module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15126.GeneralPolynomialTaming
public import Papers.arxiv_2306_15126.InfiniteBridgeNonTamability

import Mathlib.Data.Set.Card

/-!
# Main Theorem (`\label{claim}`) and Complete Synthesis of `arXiv:2306.15126v1`

Formalizes the complete proof of Theorem 1 (`\label{claim}`, `bridge.tex` lines 23–29 and
284–303) of Arathoon–Kvalheim (`arXiv:2306.15126v1`) for all `k ≥ 2` and all `n ≥ 0`, together
with a consolidated summary theorem packaging every main result of the paper:

1. **Base cases `n = 0` and `n = 1` (`zeroEquilibriaFlow`, `oneEquilibriumFlow`)**:
   - `n = 0`: constant translation `Φ_0(t, x) = x + t e_0` on `ℝ^k` has zero equilibria and
     embeds via `x ↦ (x, 1) ∈ ℝ^{k + 1}` as a global super-linearizing embedding for the nilpotent
     linear generator `A_0(z) = z_k e_0`.
   - `n = 1`: radial linear flow `Φ_1(t, x) = e^t x` on `ℝ^k` has `{0}` as its unique isolated
     equilibrium and is globally super-linearizing in `ℝ^{k + 0}`.
2. **General case `n ≥ 2` (`exists_globalSuperLinearizing_isolatedEquilibria_ge_two`)**: suspends
   the planar polynomially tamed system `exists_superLinearizing_planarMultiEquilibriaFlow` with
   `ẇ = w` on `ℝ^{k - 2}` via `prodExpFlow`, obtaining a `C^∞` flow on `ℝ^k` with `n` isolated
   equilibria admitting a global super-linearizing embedding into `ℝ^{k + r}`.
3. **Theorem 1 (`\label{claim}`, `exists_globalSuperLinearizing_isolatedEquilibria`)** and **full
   paper synthesis (`arxiv_2306_15126_main_results`)**.
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. Base cases `n = 0` and `n = 1` in arbitrary dimension `k ≥ 1` -/

section ZeroAndOneEquilibria

/-- Constant translation flow `Φ_0(t, x) = x + t e_0` on `Fin k → ℝ` (`1 ≤ k`), having zero
equilibria (`n = 0` case of Theorem 1). -/
noncomputable def zeroEquilibriaFlow {k : ℕ} (hk : 1 ≤ k) : _root_.Flow ℝ (Fin k → ℝ) where
  toFun t x := x + t • Pi.single ⟨0, hk⟩ 1
  cont' := continuous_snd.add (continuous_fst.smul continuous_const)
  map_add' t₁ t₂ x := by rw [add_comm t₁ t₂, add_smul, add_assoc]
  map_zero' x := by rw [zero_smul, add_zero]

lemma isSmoothFlow_zeroEquilibriaFlow {k : ℕ} (hk : 1 ≤ k) :
    IsSmoothFlow 𝓘(ℝ, Fin k → ℝ) (zeroEquilibriaFlow hk) :=
  isSmoothFlow_of_contDiff (contDiff_snd.add (contDiff_fst.smul contDiff_const))

lemma zeroEquilibriaFlow_fixed_empty {k : ℕ} (hk : 1 ≤ k) :
    {x : Fin k → ℝ | ∀ t : ℝ, zeroEquilibriaFlow hk t x = x} = ∅ := by
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1, fun h1 ↦ ?_⟩
  have h0 := congr_fun h1 ⟨0, hk⟩
  simp [zeroEquilibriaFlow] at h0

private noncomputable def nilpotentShiftGen {k : ℕ} (hk : 1 ≤ k) :
    (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z (Fin.natAdd k 0) • Pi.single (Fin.castAdd 1 ⟨0, hk⟩) 1
      map_add' := fun z₁ z₂ ↦ by simp [add_smul]
      map_smul' := fun c z ↦ by simp [mul_smul] }

private lemma nilpotentShiftGen_sq_zero {k : ℕ} (hk : 1 ≤ k)
    (z : Fin (k + 1) → ℝ) : nilpotentShiftGen hk (nilpotentShiftGen hk z) = 0 := by
  have hne : (Fin.natAdd k 0 : Fin (k + 1)) ≠ 0 := by
    intro h
    have hval := congr_arg Fin.val h
    simp at hval
    omega
  simp [nilpotentShiftGen, Pi.single_eq_of_ne hne]

private lemma exp_of_sq_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) (hB : ∀ z : E, B (B z) = 0) :
    NormedSpace.exp B = 1 + B := by
  have hpow2 : ∀ m : ℕ, ∀ z : E, (B ^ (2 + m)) z = 0 := by
    intro m
    induction m with
    | zero =>
      intro z
      change B (B z) = 0
      exact hB z
    | succ m ih =>
      intro z
      have heq : 2 + (m + 1) = (2 + m) + 1 := by omega
      rw [heq]
      change (B ^ (2 + m)) (B z) = 0
      exact ih (B z)
  have hpow : ∀ n : ℕ, 2 ≤ n → B ^ n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    ext z
    exact hpow2 m z
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hpow n (by omega), smul_zero]

theorem isGlobalSuperLinearizingEmbedding_zeroEquilibriaFlow {k : ℕ} (hk : 1 ≤ k) :
    IsGlobalSuperLinearizingEmbedding (zeroEquilibriaFlow hk)
      (fun x : Fin k → ℝ ↦ Fin.append x (![1] : Fin 1 → ℝ)) := by
  let f₀ : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun x ↦ Fin.append x (![1] : Fin 1 → ℝ)
  let π₀ : (Fin (k + 1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd 1 i)
  have hleft : ∀ x : Fin k → ℝ, π₀ (f₀ x) = x := fun x ↦ by
    ext i; simp [π₀, f₀, Fin.append_left]
  have hf₀_cd : ContDiff ℝ ∞ f₀ := by
    refine contDiff_pi.mpr fun idx ↦ ?_
    refine Fin.addCases ?_ ?_ idx
    · intro i
      have heq : (fun x : Fin k → ℝ ↦ f₀ x (Fin.castAdd 1 i)) = fun x ↦ x i := by
        funext x; simp [f₀, Fin.append_left]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff
    · intro r
      have heq : (fun x : Fin k → ℝ ↦ f₀ x (Fin.natAdd k r)) = fun _ ↦ (![1] : Fin 1 → ℝ) r := by
        funext x; simp [f₀, Fin.append_right]
      rw [heq]
      exact contDiff_const
  have hf₀_emb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) f₀ := by
    refine isSmoothEmbedding_of_contDiff hf₀_cd (fun x w₁ w₂ hw ↦ ?_)
      (Topology.IsEmbedding.of_leftInverse hleft π₀.continuous hf₀_cd.continuous)
    have hcomp : fderiv ℝ (π₀ ∘ f₀) x = ContinuousLinearMap.id ℝ (Fin k → ℝ) := by
      have hfun : π₀ ∘ f₀ = id := funext hleft
      rw [hfun]; exact fderiv_id
    have hchain := fderiv_comp x π₀.differentiableAt
      (hf₀_cd.differentiable (by simp)).differentiableAt
    rw [π₀.fderiv] at hchain
    have hid₁ : (π₀.comp (fderiv ℝ f₀ x)) w₁ = w₁ := by
      rw [← hchain, hcomp, ContinuousLinearMap.id_apply]
    have hid₂ : (π₀.comp (fderiv ℝ f₀ x)) w₂ = w₂ := by
      rw [← hchain, hcomp, ContinuousLinearMap.id_apply]
    rw [← hid₁, ← hid₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw]
  have heq_flow : IsEquivariantFlow (zeroEquilibriaFlow hk)
      (linearFlow (nilpotentShiftGen hk)) f₀ := by
    intro t x
    rw [linearFlow_apply, exp_of_sq_eq_zero (t • nilpotentShiftGen hk) fun z ↦ by
      simp [nilpotentShiftGen_sq_zero hk]]
    simp only [add_apply, one_apply_eq_self, smul_apply]
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      simp [f₀, zeroEquilibriaFlow, nilpotentShiftGen, Fin.append_left, Fin.append_right,
        Pi.single_apply, Fin.ext_iff]
    · intro r
      fin_cases r
      have hne : (Fin.natAdd k 0 : Fin (k + 1)) ≠ 0 := by
        intro h
        have hval := congr_arg Fin.val h
        simp at hval
        omega
      simp [f₀, zeroEquilibriaFlow, nilpotentShiftGen, Fin.append_right, Pi.single_eq_of_ne hne]
  exact ⟨⟨nilpotentShiftGen hk, hf₀_emb, heq_flow⟩, fun _ ↦ ![1], contDiff_const, fun _ ↦ rfl⟩

/-- Radial expanding linear flow `Φ_1(t, x) = e^t x` on `Fin k → ℝ`, having `{0}` as its unique
isolated equilibrium (`n = 1` case of Theorem 1). -/
noncomputable def oneEquilibriumFlow (k : ℕ) : _root_.Flow ℝ (Fin k → ℝ) :=
  linearFlow (ContinuousLinearMap.id ℝ (Fin k → ℝ))

lemma isSmoothFlow_oneEquilibriumFlow (k : ℕ) :
    IsSmoothFlow 𝓘(ℝ, Fin k → ℝ) (oneEquilibriumFlow k) :=
  isSmoothFlow_linearFlow _

lemma oneEquilibriumFlow_fixed_iff (k : ℕ) (x : Fin k → ℝ) :
    (∀ t : ℝ, oneEquilibriumFlow k t x = x) ↔ x = 0 := by
  constructor
  · intro hfix
    have hd1 := hasDerivAt_linearFlow (ContinuousLinearMap.id ℝ (Fin k → ℝ)) x 0
    have hd2 : HasDerivAt (fun t : ℝ ↦ oneEquilibriumFlow k t x) 0 0 := by
      have hconst : (fun t : ℝ ↦ oneEquilibriumFlow k t x) = fun _ ↦ x := funext hfix
      rw [hconst]
      exact hasDerivAt_const (0 : ℝ) x
    have heq := hd1.unique hd2
    simpa [oneEquilibriumFlow] using heq
  · rintro rfl t
    simp [oneEquilibriumFlow, linearFlow_apply]

theorem isGlobalSuperLinearizingEmbedding_oneEquilibriumFlow (k : ℕ) :
    IsGlobalSuperLinearizingEmbedding (oneEquilibriumFlow k)
      (fun x : Fin k → ℝ ↦ Fin.append x (0 : Fin 0 → ℝ)) := by
  let E : (Fin k → ℝ) ≃L[ℝ] (Fin (k + 0) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_zero k).symm)).toContinuousLinearEquiv
  let A₁ : (Fin (k + 0) → ℝ) →L[ℝ] (Fin (k + 0) → ℝ) :=
    (E.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (Fin k → ℝ))).comp
      E.symm.toContinuousLinearMap
  have hE_eq : ∀ x : Fin k → ℝ, E x = Fin.append x (0 : Fin 0 → ℝ) := fun x ↦ by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      rw [Fin.append_left]
      simp [E]
    · intro r
      exact Fin.elim0 r
  have heq_fun : (fun x : Fin k → ℝ ↦ Fin.append x (0 : Fin 0 → ℝ)) = E :=
    (funext hE_eq).symm
  have hlin : IsLinearizingEmbeddingIn 𝓘(ℝ, Fin k → ℝ) (oneEquilibriumFlow k) A₁ E := by
    refine ⟨E.toDiffeomorph.isSmoothEmbedding, ?_⟩
    simpa [oneEquilibriumFlow, A₁] using
      continuousLinearEquiv_isEquivariantFlow_linearFlow E
        (ContinuousLinearMap.id ℝ (Fin k → ℝ))
  rw [heq_fun]
  exact ⟨⟨A₁, hlin⟩, fun _ ↦ 0, contDiff_const, fun x ↦ hE_eq x⟩

end ZeroAndOneEquilibria

/-! ### 2. Theorem 1 (`\label{claim}`) for all `k ≥ 2`, `n ≥ 0` and full paper synthesis -/

section MainTheoremAndSynthesis

private noncomputable def finCongrCLE {m n : ℕ} (h : m = n) :
    (Fin m → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)).toContinuousLinearEquiv

private lemma finCongrCLE_append {k d r : ℕ} (hkd : 2 + d = k) (hkr : (2 + d) + r = k + r)
    (y : Fin (2 + d) → ℝ) (w : Fin r → ℝ) :
    finCongrCLE hkr (Fin.append y w) = Fin.append (finCongrCLE hkd y) w := by
  ext idx
  refine Fin.addCases ?_ ?_ idx
  · intro i
    have hcast : finCongr hkr.symm (Fin.castAdd r i) =
        Fin.castAdd r (finCongr hkd.symm i) := by
      ext; simp
    simp [finCongrCLE, Fin.append_left, hcast]
  · intro j
    have hnat : finCongr hkr.symm (Fin.natAdd k j) = Fin.natAdd (2 + d) j := by
      ext; simp [hkd]
    simp [finCongrCLE, Fin.append_right, hnat]

private lemma bridgeEquilibriumParam_inj {j₁ j₂ : ℕ}
    (heq : bridgeEquilibriumParam j₁ = bridgeEquilibriumParam j₂) : j₁ = j₂ := by
  have h0 := congr_fun heq 0
  simp only [bridgeEquilibriumParam_def, Matrix.cons_val_zero] at h0
  exact Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ))

/-- **Theorem 1 (`\label{claim}`, `n ≥ 2`)**: for every `k ≥ 2` and every `n ≥ 2`, there exist
`r : ℕ`, a `C^∞` flow `Φ` on `Fin k → ℝ` with `n` isolated equilibria, and a global
super-linearizing embedding `f : (Fin k → ℝ) → (Fin (k + r) → ℝ)`. -/
theorem exists_globalSuperLinearizing_isolatedEquilibria_ge_two {k n : ℕ}
    (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ (r : ℕ) (Φ : _root_.Flow ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → (Fin (k + r) → ℝ)),
      IsSmoothFlow 𝓘(ℝ, Fin k → ℝ) Φ ∧
      (∃ s : Finset (Fin k → ℝ), s.card = n ∧
        {x : Fin k → ℝ | ∀ t : ℝ, Φ t x = x} = (s : Set (Fin k → ℝ))) ∧
      (∀ x₀ : Fin k → ℝ, (∀ t : ℝ, Φ t x₀ = x₀) →
        ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, (∀ t : ℝ, Φ t x = x) → x = x₀) ∧
      IsGlobalSuperLinearizingEmbedding Φ f := by
  let d := k - 2
  have hkd : 2 + d = k := by omega
  let e : (Fin (2 + d) → ℝ) ≃L[ℝ] (Fin k → ℝ) := finCongrCLE hkd
  obtain ⟨Φ₂', h₂, T₂, rfl, hglob₂⟩ := exists_superLinearizing_planarMultiEquilibriaFlow hn
  let r := Fintype.card (MultiIndexDegLE 3 (2 * n - 1)) - 2
  have hkr : (2 + d) + r = k + r := by omega
  let e_amb : (Fin ((2 + d) + r) → ℝ) ≃L[ℝ] (Fin (k + r) → ℝ) := finCongrCLE hkr
  let Φ_sus := prodExpFlow (h₂.conjSmoothFlow (planarMultiEquilibriaFlow hn)) d
  have hΦ_sus_smooth : IsSmoothFlow 𝓘(ℝ, Fin (2 + d) → ℝ) Φ_sus :=
    isSmoothFlow_prodExpFlow
      (h₂.isSmoothFlow_conjSmoothFlow (isSmoothFlow_planarMultiEquilibriaFlow hn)) d
  obtain ⟨g_sus, hg_sus⟩ := isGlobalSuperLinearizingEmbedding_prodExpFlow hglob₂ d
  let Φ : _root_.Flow ℝ (Fin k → ℝ) := e.toDiffeomorph.conjSmoothFlow Φ_sus
  let f : (Fin k → ℝ) → (Fin (k + r) → ℝ) := fun x ↦ e_amb (g_sus (e.symm x))
  refine ⟨r, Φ, f, e.toDiffeomorph.isSmoothFlow_conjSmoothFlow hΦ_sus_smooth, ?_, ?_, ?_⟩
  · let pt : Fin n → (Fin k → ℝ) := fun j ↦
      e (Fin.append (h₂ (bridgeEquilibriumParam j.1)) (0 : Fin d → ℝ))
    have hpt_inj : Function.Injective pt := by
      intro j₁ j₂ heq
      have h1 := e.injective heq
      have h2 : h₂ (bridgeEquilibriumParam j₁.1) = h₂ (bridgeEquilibriumParam j₂.1) := by
        ext i
        have hi := congr_fun h1 (Fin.castAdd d i)
        simpa [Fin.append_left] using hi
      exact Fin.ext (bridgeEquilibriumParam_inj (h₂.injective h2))
    refine ⟨Finset.univ.image pt, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_fin]
    · ext x
      simp only [mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
      constructor
      · intro hfix
        have hfix_sus : ∀ t : ℝ, Φ_sus t (e.symm x) = e.symm x := by
          intro t
          have ht := congr_arg e.symm (hfix t)
          simpa [Φ, Diffeomorph.conjSmoothFlow_apply] using ht
        rw [fixed_prodExpFlow_iff] at hfix_sus
        obtain ⟨hfix₂, hy⟩ := hfix_sus
        let x₂ : Fin 2 → ℝ := fun i ↦ e.symm x (Fin.castAdd d i)
        have hfix_plan : ∀ t : ℝ, planarMultiEquilibriaFlow hn t (h₂.symm x₂) =
            h₂.symm x₂ := by
          intro t
          have ht := congr_arg h₂.symm (hfix₂ t)
          simpa [Diffeomorph.conjSmoothFlow_apply, x₂] using ht
        obtain ⟨j, hj, hj_eq⟩ := (planarMultiEquilibriaFlow_fixed_iff hn _).mp hfix_plan
        refine ⟨⟨j, hj⟩, ?_⟩
        dsimp only [pt]
        have hx_split : e.symm x =
            Fin.append (h₂ (bridgeEquilibriumParam j)) (0 : Fin d → ℝ) := by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i
            have hi := congr_arg h₂ hj_eq
            simp only [Diffeomorph.apply_symm_apply] at hi
            simpa [Fin.append_left, x₂] using congr_fun hi i
          · intro m
            simpa [Fin.append_right] using congr_fun hy m
        rw [← hx_split, e.apply_symm_apply]
      · rintro ⟨⟨j, hj⟩, rfl⟩ t
        have hfix₂ : ∀ s : ℝ, (h₂.conjSmoothFlow (planarMultiEquilibriaFlow hn)) s
            (h₂ (bridgeEquilibriumParam j)) = h₂ (bridgeEquilibriumParam j) := by
          intro s
          simp only [Diffeomorph.conjSmoothFlow_apply, Diffeomorph.symm_apply_apply]
          congr 1
          exact (planarMultiEquilibriaFlow_fixed_iff hn _).mpr ⟨j, hj, rfl⟩ s
        have happ_left :
            (fun i ↦ Fin.append (h₂ (bridgeEquilibriumParam j)) (0 : Fin d → ℝ)
              (Fin.castAdd d i)) = h₂ (bridgeEquilibriumParam j) := by
          ext i; simp [Fin.append_left]
        have hfix_sus : ∀ s : ℝ, Φ_sus s
            (Fin.append (h₂ (bridgeEquilibriumParam j)) (0 : Fin d → ℝ)) =
            Fin.append (h₂ (bridgeEquilibriumParam j)) (0 : Fin d → ℝ) := by
          rw [fixed_prodExpFlow_iff]
          refine ⟨?_, by ext r; simp [Fin.append_right]⟩
          rw [happ_left]
          exact hfix₂
        dsimp only [Φ, pt]
        rw [Diffeomorph.conjSmoothFlow_apply]
        simp [hfix_sus t]
  · intro x₀ hfix
    have hfix_sus : ∀ t : ℝ, Φ_sus t (e.symm x₀) = e.symm x₀ := by
      intro t
      have ht := congr_arg e.symm (hfix t)
      simpa [Φ, Diffeomorph.conjSmoothFlow_apply] using ht
    have hfix_split := (fixed_prodExpFlow_iff _ _ _).mp hfix_sus
    have hfix_plan : ∀ t : ℝ,
        planarMultiEquilibriaFlow hn t (h₂.symm fun i ↦ e.symm x₀ (Fin.castAdd d i)) =
          h₂.symm fun i ↦ e.symm x₀ (Fin.castAdd d i) := by
      intro t
      have ht := congr_arg h₂.symm (hfix_split.1 t)
      simpa [Diffeomorph.conjSmoothFlow_apply] using ht
    obtain ⟨U₂, hU₂_nhds, hU₂_iso⟩ := isolated_fixed_planarMultiEquilibriaFlow hn hfix_plan
    have hiso₂ : ∃ V₂ ∈ 𝓝 (fun i : Fin 2 ↦ e.symm x₀ (Fin.castAdd d i)),
        ∀ u ∈ V₂, (∀ t : ℝ, (h₂.conjSmoothFlow (planarMultiEquilibriaFlow hn)) t u = u) →
          u = fun i : Fin 2 ↦ e.symm x₀ (Fin.castAdd d i) := by
      refine ⟨h₂.symm ⁻¹' U₂, h₂.symm.continuous.continuousAt.preimage_mem_nhds hU₂_nhds,
        fun u hu hfu ↦ ?_⟩
      have hfu' : ∀ t : ℝ, planarMultiEquilibriaFlow hn t (h₂.symm u) = h₂.symm u := by
        intro t
        have ht := congr_arg h₂.symm (hfu t)
        simpa [Diffeomorph.conjSmoothFlow_apply] using ht
      have heq := hU₂_iso (h₂.symm u) hu hfu'
      have heq' := congr_arg h₂ heq
      simpa using heq'
    obtain ⟨V_sus, hV_nhds, hV_iso⟩ := isolated_fixed_prodExpFlow d hiso₂
    have hx₀_eq : Fin.append (fun i ↦ e.symm x₀ (Fin.castAdd d i)) (0 : Fin d → ℝ) = e.symm x₀ := by
      ext idx
      refine Fin.addCases ?_ ?_ idx
      · intro i; simp [Fin.append_left]
      · intro j; simp [Fin.append_right, congr_fun hfix_split.2 j]
    rw [hx₀_eq] at hV_nhds hV_iso
    refine ⟨e.symm ⁻¹' V_sus, e.symm.continuous.continuousAt.preimage_mem_nhds hV_nhds,
      fun x hx hfx ↦ ?_⟩
    have hfx_sus : ∀ t : ℝ, Φ_sus t (e.symm x) = e.symm x := by
      intro t
      have ht := congr_arg e.symm (hfx t)
      simpa [Φ, Diffeomorph.conjSmoothFlow_apply] using ht
    have heq_sus := hV_iso (e.symm x) hx hfx_sus
    have heq := congr_arg e heq_sus
    simpa using heq
  · obtain ⟨⟨A_sus, hemb_sus, heq_sus⟩, p_sus, hp_sus_cd, hform_sus⟩ := hg_sus
    let A : (Fin (k + r) → ℝ) →L[ℝ] (Fin (k + r) → ℝ) :=
      (e_amb.toContinuousLinearMap.comp A_sus).comp e_amb.symm.toContinuousLinearMap
    refine ⟨⟨A, ?_, ?_⟩, fun x ↦ p_sus (e.symm x),
      hp_sus_cd.comp e.symm.contDiff, fun x ↦ ?_⟩
    · exact e_amb.toDiffeomorph.isSmoothEmbedding.comp
        (hemb_sus.comp e.symm.toDiffeomorph.isSmoothEmbedding)
    · intro t x
      have h1 := (continuousLinearEquiv_isEquivariantFlow_linearFlow e_amb A_sus).comp heq_sus
      have h2 := h1 t (e.symm x)
      dsimp only [f, Φ, A]
      rw [Diffeomorph.conjSmoothFlow_apply]
      simp only [ContinuousLinearEquiv.coe_toDiffeomorph,
        ContinuousLinearEquiv.symm_apply_apply]
      exact h2
    · dsimp only [f]
      rw [hform_sus (e.symm x), finCongrCLE_append hkd hkr, e.apply_symm_apply]

/-- **Theorem 1 (`\label{claim}`, `bridge.tex` lines 23–29)**: for every `k ≥ 2` and every
`n ≥ 0`, there exists a `C^∞` dynamical system on `Fin k → ℝ` with `n` isolated equilibria
which admits a global super-linearizing embedding into `Fin (k + r) → ℝ`. -/
theorem exists_globalSuperLinearizing_isolatedEquilibria {k n : ℕ} (hk : 2 ≤ k) :
    ∃ (r : ℕ) (Φ : _root_.Flow ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → (Fin (k + r) → ℝ)),
      IsSmoothFlow 𝓘(ℝ, Fin k → ℝ) Φ ∧
      (∃ s : Finset (Fin k → ℝ), s.card = n ∧
        {x : Fin k → ℝ | ∀ t : ℝ, Φ t x = x} = (s : Set (Fin k → ℝ))) ∧
      (∀ x₀ : Fin k → ℝ, (∀ t : ℝ, Φ t x₀ = x₀) →
        ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, (∀ t : ℝ, Φ t x = x) → x = x₀) ∧
      IsGlobalSuperLinearizingEmbedding Φ f := by
  have hk1 : 1 ≤ k := by omega
  rcases n with _ | _ | n'
  · refine ⟨1, zeroEquilibriaFlow hk1,
      fun x ↦ Fin.append x (![1] : Fin 1 → ℝ),
      isSmoothFlow_zeroEquilibriaFlow hk1,
      ⟨∅, rfl, by simpa using zeroEquilibriaFlow_fixed_empty hk1⟩,
      fun x₀ hfix ↦ ?_,
      isGlobalSuperLinearizingEmbedding_zeroEquilibriaFlow hk1⟩
    have hemp : x₀ ∈ (∅ : Set (Fin k → ℝ)) := by
      rw [← zeroEquilibriaFlow_fixed_empty hk1]
      exact hfix
    exact False.elim hemp
  · refine ⟨0, oneEquilibriumFlow k,
      fun x ↦ Fin.append x (0 : Fin 0 → ℝ),
      isSmoothFlow_oneEquilibriumFlow k,
      ⟨{0}, Finset.card_singleton 0, ?_⟩,
      fun x₀ hfix ↦ ?_,
      isGlobalSuperLinearizingEmbedding_oneEquilibriumFlow k⟩
    · ext x
      simp [oneEquilibriumFlow_fixed_iff]
    · obtain rfl := (oneEquilibriumFlow_fixed_iff k x₀).mp hfix
      refine ⟨univ, univ_mem, fun x _ hx ↦ (oneEquilibriumFlow_fixed_iff k x).mp hx⟩
  · exact exists_globalSuperLinearizing_isolatedEquilibria_ge_two hk (by omega)

/-- **Master synthesis theorem for `arXiv:2306.15126v1` (Arathoon & Kvalheim)**: packages
1. Proposition 1 (`\label{only_prop}`): polynomial taming criterion for graphlikeness of
   `veroneseDelta d m ∘ f`;
2. Example 1 (`\label{first_example}`): planar `C^∞` flow `planarTwoEquilibriaFlow` with two
   isolated equilibria `(±1, 0)` linearizable in `(ℝ^3, saddleCenterGen3)`;
3. Remark 2 (`\label{extended}`): planar `C^∞` flow `planarCountableEquilibriaFlow` with
   countably infinitely many isolated equilibria `(2j - 1, 0)` linearizable in `ℝ^3`;
4. Example 2 (`\label{second_example}`): global smooth conjugacy of `planarTwoEquilibriaFlow` to a
   planar flow admitting a global super-linearizing embedding into `P^3((ℝ^3)^*) ≅ ℝ^{20}`;
5. Remark 4: polynomial non-tamability of `Σ^∞ ∩ {y = 0}`;
6. Theorem 1 (`\label{claim}`): global super-linearization of `C^∞` flows on `ℝ^k` (`k ≥ 2`) with
   any finite number `n ≥ 0` of isolated equilibria. -/
theorem arxiv_2306_15126_main_results :
    (∀ {k d m : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ)) (f : U → (Fin d → ℝ)),
      IsPolynomiallyTamed U f m ↔
        ∃ π : SymPolySpace d m →L[ℝ] (Fin k → ℝ),
          IsTransverseLinearSlice U (veroneseDelta d m ∘ f) π) ∧
    (IsSmoothFlow 𝓘(ℝ, Fin 2 → ℝ) planarTwoEquilibriaFlow ∧
      IsLinearizingEmbeddingIn 𝓘(ℝ, Fin 2 → ℝ) planarTwoEquilibriaFlow
        saddleCenterGen3 (bridgeEmbed 2) ∧
      {u : Fin 2 → ℝ | ∀ t : ℝ, planarTwoEquilibriaFlow t u = u} =
        ({![(-1 : ℝ), 0], ![1, 0]} : Set (Fin 2 → ℝ))) ∧
    (IsSmoothFlow 𝓘(ℝ, Fin 2 → ℝ) planarCountableEquilibriaFlow ∧
      IsLinearizingEmbeddingIn 𝓘(ℝ, Fin 2 → ℝ) planarCountableEquilibriaFlow
        saddleCenterGen3 bridgeEmbedInf ∧
      ∀ u : Fin 2 → ℝ, (∀ t : ℝ, planarCountableEquilibriaFlow t u = u) ↔
        ∃ j : ℕ, u = bridgeEquilibriumParam j) ∧
    (∃ (Φ' : _root_.Flow ℝ (Fin 2 → ℝ))
        (h : Diffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) ∞)
        (T : SymPolySpace 3 3 ≃L[ℝ]
          (Fin (2 + (Fintype.card (MultiIndexDegLE 3 3) - 2)) → ℝ)),
        Φ' = h.conjSmoothFlow planarTwoEquilibriaFlow ∧
        IsGlobalSuperLinearizingEmbedding Φ'
          ((T ∘ veroneseDelta 3 3 ∘ bridgeEmbed 2) ∘ h.symm)) ∧
    (¬ ∃ p : MvPolynomial (Fin 2) ℝ,
      ∀ t : ℝ, deriv (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) p) t ≠ 0) ∧
    (∀ {k n : ℕ}, 2 ≤ k →
      ∃ (r : ℕ) (Φ : _root_.Flow ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → (Fin (k + r) → ℝ)),
        IsSmoothFlow 𝓘(ℝ, Fin k → ℝ) Φ ∧
        (∃ s : Finset (Fin k → ℝ), s.card = n ∧
          {x : Fin k → ℝ | ∀ t : ℝ, Φ t x = x} = (s : Set (Fin k → ℝ))) ∧
        (∀ x₀ : Fin k → ℝ, (∀ t : ℝ, Φ t x₀ = x₀) →
          ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, (∀ t : ℝ, Φ t x = x) → x = x₀) ∧
        IsGlobalSuperLinearizingEmbedding Φ f) := by
  refine ⟨fun U f ↦ isPolynomiallyTamed_iff_exists_transverseLinearSlice_veroneseDelta U f,
    ⟨isSmoothFlow_planarMultiEquilibriaFlow (by decide : 2 ≤ 2),
      isLinearizingEmbeddingIn_planarMultiEquilibriaFlow (by decide : 2 ≤ 2), ?_⟩,
    ⟨isSmoothFlow_planarCountableEquilibriaFlow,
      isLinearizingEmbeddingIn_planarCountableEquilibriaFlow,
      planarCountableEquilibriaFlow_fixed_iff⟩,
    exists_superLinearizing_planarTwoEquilibriaFlow,
    not_exists_polyTaming_bridgeInfSliceZero,
    fun hk ↦ exists_globalSuperLinearizing_isolatedEquilibria hk⟩
  ext u
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    planarTwoEquilibriaFlow_fixed_iff, bridgeEquilibriumParam_def]
  norm_num

end MainTheoremAndSynthesis

end Papers.arxiv_2306_15126
