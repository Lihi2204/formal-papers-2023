module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v1),
   https://arxiv.org/abs/2312.00605v1, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.TwistedFrobeniusCoproduct
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import Papers.arxiv_2312_00605.LocalClusterGates
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Section 5.2 (Part II): Finite-Depth Cluster Circuit, Flux Sectors, and Stabilizers

Second half of Section 5.2 (`sec:reference`) of Gabriel Wong's *"Edge modes, extended TQFT, and
measurement based quantum computation"* (`arXiv:2312.00605v1`) under standard Lean axioms,
building on `Papers.arxiv_2312_00605.LocalClusterGates`:
4. Finite-depth cluster ring circuit `clusterRingCZ`, layered decomposition `oddLayerCZ ∘
   evenLayerCZ`, and exact equality `clusterRingState_eq_sum_mpsTrace` between
   `clusterRingState N` and the closed MPS trace expansion.
5. Flux-sector orthogonal decomposition `fluxSectorSubmodule`, repaired global symmetry charges
   `chargeQ1`, `chargeQ2`, cluster stabilizers `clusterStabilizer`, stabilizer match with
   `l̃_k ∘ r̃_{k+1}`, and stabilizer invariance of `clusterRingState N`.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped InnerProductSpace Matrix
open QuantumInformation TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

/-! ### 4. Finite-Depth Cluster Ring State and Exact MPS Trace Formula -/

section FiniteDepthClusterState

private lemma noncommProd_cphaseOp {ι : Type*} {m : ℕ} (s : Finset ι) (u v : ι → Fin m) :
    s.noncommProd (fun t ↦ cphaseOp (u t) (v t)) (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _) =
      diagBasisOp (fun x ↦ ∏ t ∈ s, bitSpin (x (u t) && x (v t))) := by
  suffices h : ∀ (s : Finset ι)
      (comm : (s : Set ι).Pairwise (Function.onFun Commute fun t ↦ cphaseOp (u t) (v t))),
      s.noncommProd (fun t ↦ cphaseOp (u t) (v t)) comm =
        diagBasisOp (fun x ↦ ∏ t ∈ s, bitSpin (x (u t) && x (v t))) from
    h s (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _)
  intro s comm; classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp_rw [Finset.prod_empty]
    change LinearMap.id = diagBasisOp 1
    exact diagBasisOp_one.symm
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]
    change cphaseOp (u a) (v a) ∘ₗ diagBasisOp _ = _
    rw [cphaseOp_def]
    refine (diagBasisOp_comp _ _).trans ?_
    congr 1; ext x; rw [Finset.prod_insert ha]; rfl

/-- Finite-depth cluster ring entangler $\prod_{a \in \mathrm{Fin}(2N)} \mathrm{CZ}_{a, a+1}$ on
`QubitSpace (2 * N)`. -/
def clusterRingCZ (N : ℕ) [NeZero N] : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (Finset.univ : Finset (Fin (2 * N))).noncommProd (fun a ↦ cphaseOp a (a + 1))
    (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _)

theorem clusterRingCZ_def (N : ℕ) [NeZero N] :
    clusterRingCZ N = (Finset.univ : Finset (Fin (2 * N))).noncommProd
      (fun a ↦ cphaseOp a (a + 1)) (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _) := by rfl

/-- Even-bond layer $\prod_{k \in \mathrm{Fin}\,N} \mathrm{CZ}_{2k, 2k+1}$ (`finitedep-1.png`). -/
def evenLayerCZ (N : ℕ) : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (Finset.univ : Finset (Fin N)).noncommProd (fun k ↦ cphaseOp (evenSite k) (oddSite k))
    (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _)

theorem evenLayerCZ_def (N : ℕ) :
    evenLayerCZ N = (Finset.univ : Finset (Fin N)).noncommProd
      (fun k ↦ cphaseOp (evenSite k) (oddSite k))
      (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _) := by rfl

/-- Odd-bond layer $\prod_{k \in \mathrm{Fin}\,N} \mathrm{CZ}_{2k+1, 2k+2}$
(`finitedep-1.png`). -/
def oddLayerCZ (N : ℕ) [NeZero N] : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (Finset.univ : Finset (Fin N)).noncommProd (fun k ↦ cphaseOp (oddSite k) (evenSite (k + 1)))
    (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _)

theorem oddLayerCZ_def (N : ℕ) [NeZero N] :
    oddLayerCZ N = (Finset.univ : Finset (Fin N)).noncommProd
      (fun k ↦ cphaseOp (oddSite k) (evenSite (k + 1)))
      (fun _ _ _ _ _ ↦ commute_cphaseOp _ _ _ _) := by
  rfl

theorem evenSite_add_one {N : ℕ} [NeZero N] (k : Fin N) : evenSite k + 1 = oddSite k := by
  ext
  have h2N : 0 < 2 * N := by have := NeZero.pos N; omega
  rw [Fin.val_add, evenSite_val, oddSite_val, Fin.val_one',
    Nat.mod_eq_of_lt (by omega : 1 < 2 * N),
    Nat.mod_eq_of_lt (by omega : 2 * k.val + 1 < 2 * N)]

theorem oddSite_add_one {N : ℕ} [NeZero N] (k : Fin N) :
    oddSite k + 1 = evenSite (k + 1) := by
  ext
  have hN : 0 < N := NeZero.pos N
  rw [Fin.val_add, oddSite_val, evenSite_val, Fin.val_add, Fin.val_one', Fin.val_one',
    Nat.mod_eq_of_lt (by omega : 1 < 2 * N)]
  rcases eq_or_ne N 1 with rfl | hN1
  · fin_cases k; simp
  · rw [Nat.mod_eq_of_lt (by omega : 1 < N),
      show 2 * k.val + 1 + 1 = 2 * (k.val + 1) by omega, Nat.mul_mod_mul_left]

theorem prod_fin_two_mul {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin (2 * N) → M) :
    (∏ a : Fin (2 * N), f a) = (∏ k : Fin N, f (evenSite k)) * (∏ k : Fin N, f (oddSite k)) := by
  let hequiv : (Fin N ⊕ Fin N) ≃ Fin (2 * N) :=
    { toFun := Sum.elim evenSite oddSite
      invFun := fun a ↦ if a.val % 2 = 0
        then Sum.inl ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
        else Sum.inr ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
      left_inv := fun s ↦ by
        rcases s with k | k
        · simp [evenSite_val]
        · have hm : (2 * k.val + 1) % 2 = 1 := by omega
          have hd : (2 * k.val + 1) / 2 = k.val := by omega
          simp [oddSite_val, hm, hd]
      right_inv := fun a ↦ by
        rcases Nat.mod_two_eq_zero_or_one a.val with hm | hm
        · simp [hm, Fin.ext_iff, evenSite_val]; omega
        · simp [hm, Fin.ext_iff, oddSite_val]; omega }
  rw [← Fintype.prod_equiv hequiv
    (Sum.elim (fun k : Fin N ↦ f (evenSite k)) (fun k : Fin N ↦ f (oddSite k)))
    f (fun s ↦ by rcases s with k | k <;> rfl)]
  exact Fintype.prod_sum_type _

theorem clusterRingCZ_eq_diagBasisOp (N : ℕ) [NeZero N] :
    clusterRingCZ N = diagBasisOp (fun x ↦ ∏ a : Fin (2 * N), bitSpin (x a && x (a + 1))) := by
  rw [clusterRingCZ_def]
  exact noncommProd_cphaseOp _ _ _

theorem evenLayerCZ_comm_oddLayerCZ (N : ℕ) [NeZero N] :
    evenLayerCZ N ∘ₗ oddLayerCZ N = oddLayerCZ N ∘ₗ evenLayerCZ N := by
  rw [evenLayerCZ_def, oddLayerCZ_def, noncommProd_cphaseOp, noncommProd_cphaseOp,
    diagBasisOp_comp, diagBasisOp_comp]
  congr 1
  exact mul_comm _ _

theorem clusterRingCZ_eq_oddLayerCZ_comp_evenLayerCZ (N : ℕ) [NeZero N] :
    clusterRingCZ N = oddLayerCZ N ∘ₗ evenLayerCZ N := by
  rw [clusterRingCZ_eq_diagBasisOp, evenLayerCZ_def, oddLayerCZ_def, noncommProd_cphaseOp,
    noncommProd_cphaseOp, diagBasisOp_comp]
  congr 1; ext x
  simp only [Pi.mul_apply, prod_fin_two_mul, evenSite_add_one, oddSite_add_one, mul_comm]

@[simp] theorem clusterRingCZ_comp_self (N : ℕ) [NeZero N] :
    clusterRingCZ N ∘ₗ clusterRingCZ N = LinearMap.id := by
  rw [clusterRingCZ_eq_diagBasisOp, diagBasisOp_comp]
  have h1 : (fun x : Fin (2 * N) → Bool ↦ ∏ a : Fin (2 * N), bitSpin (x a && x (a + 1))) *
      (fun x : Fin (2 * N) → Bool ↦ ∏ a : Fin (2 * N), bitSpin (x a && x (a + 1))) = 1 := by
    ext x; simp [← Finset.prod_mul_distrib]
  rw [h1, diagBasisOp_one]

/-- Finite-depth cluster ring state $|\mathcal{C}_{2N}\rangle = \prod_a \mathrm{CZ}_{a,a+1}
|+\rangle^{\otimes 2N}$. -/
noncomputable def clusterRingState (N : ℕ) [NeZero N] : QubitSpace (2 * N) :=
  clusterRingCZ N (xBasisKet (fun _ ↦ false))

theorem clusterRingState_def (N : ℕ) [NeZero N] :
    clusterRingState N = clusterRingCZ N (xBasisKet (fun _ ↦ false)) := by rfl

private lemma mpsEntry_eq_sum_odd (g : KleinFour) (u v : Bool) :
    ((1 / 2 : ℂ) • pauliBasisMat g) (finTwoEquiv.symm v) (finTwoEquiv.symm u) =
      (1 / 4 : ℂ) * (bitSpin (zmod2ToBool g.toAdd.2 && u) : ℂ) *
        ∑ b : Bool, (bitSpin (zmod2ToBool g.toAdd.1 && b) : ℂ) *
          (bitSpin (u && b) : ℂ) * (bitSpin (b && v) : ℂ) := by
  induction g using kleinFour_cases <;> cases u <;> cases v <;>
    simp [pauliBasisMat_def, finTwoEquiv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem list_ofFn_rev_prod_apply {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) (M : Fin m → Matrix ι ι ℂ) (i₀ i_end : ι),
      (List.ofFn fun r : Fin m ↦ M (Fin.rev r)).prod i_end i₀ =
        ∑ c : Fin (m + 1) → ι,
          if c 0 = i₀ ∧ c (Fin.last m) = i_end then
            ∏ r : Fin m, M r (c r.succ) (c r.castSucc)
          else 0
  | 0, M, i₀, i_end => by
    simp only [List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero, Matrix.one_apply]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
      (fun c : Fin 1 → ι ↦ if c 0 = i₀ ∧ c (Fin.last 0) = i_end then (1 : ℂ) else 0)
      (fun i : ι ↦ if i = i₀ ∧ i = i_end then (1 : ℂ) else 0) fun _ ↦ rfl]
    by_cases h : i_end = i₀
    · subst h; simp
    · have hfalse : ∀ x : ι, ¬ (x = i₀ ∧ x = i_end) := fun x ⟨h1, h2⟩ ↦ h (h2.symm.trans h1)
      simp [h, hfalse]
  | m + 1, M, i₀, i_end => by
    have hrev : (fun r : Fin (m + 1) ↦ M (Fin.rev r)) =
        Fin.cons (M (Fin.last m)) (fun r : Fin m ↦ M (Fin.rev r).castSucc) := by
      ext r; cases r using Fin.cases with | zero => simp | succ r => simp [Fin.rev_succ]
    rw [hrev, List.ofFn_cons, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_ofFn_rev_prod_apply m (fun r : Fin m ↦ M r.castSucc) i₀]
    have hlhs : (∑ u : ι, M (Fin.last m) i_end u * ∑ c : Fin (m + 1) → ι,
        if c 0 = i₀ ∧ c (Fin.last m) = u then
          ∏ r : Fin m, M r.castSucc (c r.succ) (c r.castSucc) else 0) =
        ∑ c : Fin (m + 1) → ι, if c 0 = i₀ then
          M (Fin.last m) i_end (c (Fin.last m)) *
            ∏ r : Fin m, M r.castSucc (c r.succ) (c r.castSucc) else 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single (c (Fin.last m))]
      · by_cases h0 : c 0 = i₀ <;> simp [h0]
      · intro u _ hu; simp [hu.symm]
      · simp
    let heq : (Fin (m + 1) → ι) × ι ≃ (Fin (m + 2) → ι) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun c ↦ (fun r ↦ c r.castSucc, c (Fin.last (m + 1)))
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun c ↦ by
          ext r; cases r using Fin.lastCases with | last => simp | cast r => simp }
    rw [hlhs, ← Fintype.sum_equiv heq
      (fun p : (Fin (m + 1) → ι) × ι ↦
        if heq p 0 = i₀ ∧ heq p (Fin.last (m + 1)) = i_end then
          ∏ r : Fin (m + 1), M r (heq p r.succ) (heq p r.castSucc) else 0)
      (fun c : Fin (m + 2) → ι ↦
        if c 0 = i₀ ∧ c (Fin.last (m + 1)) = i_end then
          ∏ r : Fin (m + 1), M r (c r.succ) (c r.castSucc) else 0)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    dsimp only [heq, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single i_end]
    · have h0 : (Fin.snoc c i_end : Fin (m + 2) → ι) 0 = c 0 := by
        rw [← Fin.castSucc_zero (n := m + 1), Fin.snoc_castSucc]
      simp only [h0, Fin.snoc_last, and_true]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      by_cases hc : c 0 = i₀ <;> simp [hc, mul_comm]
    · intro x _ hx; simp [hx]
    · simp

theorem trace_list_ofFn_rev_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) [NeZero N] (M : Fin N → Matrix ι ι ℂ) :
    (List.ofFn fun k : Fin N ↦ M (Fin.rev k)).prod.trace =
      ∑ z : Fin N → ι, ∏ k : Fin N, M k (z (k + 1)) (z k) := by
  have hN : 0 < N := NeZero.pos N
  rw [Matrix.trace]; simp only [Matrix.diag_apply, list_ofFn_rev_prod_apply]
  have hlhs : (∑ i₀ : ι, ∑ c : Fin (N + 1) → ι,
      if c 0 = i₀ ∧ c (Fin.last N) = i₀ then
        ∏ k : Fin N, M k (c k.succ) (c k.castSucc) else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) → ι ↦ c (Fin.last N) = c 0),
        ∏ k : Fin N, M k (c k.succ) (c k.castSucc) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (c 0)]
    · by_cases h : c (Fin.last N) = c 0 <;> simp [h]
    · intro i₀ _ hi₀; simp [Ne.symm hi₀]
    · simp
  rw [hlhs]
  let f : (Fin N → ι) → (Fin (N + 1) → ι) := fun z r ↦ z ⟨r.val % N, Nat.mod_lt _ hN⟩
  refine (Finset.sum_nbij' f (fun c k ↦ c k.castSucc) ?_ ?_ ?_ ?_ ?_).symm
  · intro z _; simp [f, Fin.val_last]
  · intro c _; exact Finset.mem_univ _
  · intro z _; ext k; simp [f, Nat.mod_eq_of_lt k.isLt]
  · intro c hc
    have hcl : c (Fin.last N) = c 0 := (Finset.mem_filter.mp hc).2
    ext r; cases r using Fin.lastCases with
    | last => simpa [f, Nat.mod_self] using hcl.symm
    | cast k => simp [f, Nat.mod_eq_of_lt k.isLt]
  · intro z _
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk0 : (⟨k.castSucc.val % N, Nat.mod_lt _ hN⟩ : Fin N) = k := by
      ext; simp [Nat.mod_eq_of_lt k.isLt]
    have hk1 : (⟨k.succ.val % N, Nat.mod_lt _ hN⟩ : Fin N) = k + 1 := by
      ext; change (k.val + 1) % N = (k.val + 1 % N) % N
      rcases eq_or_ne N 1 with rfl | hN1
      · fin_cases k; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < N)]
    simp only [f, hk0, hk1]

theorem inner_latticeBasisKet_clusterRingState (N : ℕ) [NeZero N] (hs : Fin N → KleinFour) :
    ⟪latticeBasisKet hs, clusterRingState N⟫_ℂ =
      (List.ofFn fun k : Fin N ↦ (1 / 2 : ℂ) • pauliBasisMat (hs (Fin.rev k))).prod.trace := by
  rw [clusterRingState_def, clusterRingCZ_eq_diagBasisOp]
  simp only [PiLp.inner_apply, RCLike.inner_apply, latticeBasisKet_def, xBasisKet_apply,
    diagBasisOp_apply, Bool.false_and, bitSpin_false, Complex.ofReal_one, Finset.prod_const_one,
    mul_one, map_mul, map_prod, Complex.conj_ofReal, Complex.ofReal_prod]
  have hterm : ∀ z : Fin (2 * N) → Bool,
      ((∏ a : Fin (2 * N), (bitSpin (z a && z (a + 1)) : ℂ)) *
          (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ)) *
        ((((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) *
          ∏ a : Fin (2 * N), (bitSpin (latticeKleinEquiv N hs a && z a) : ℂ)) =
      (1 / 4 : ℂ) ^ N *
        ((∏ a : Fin (2 * N), (bitSpin (latticeKleinEquiv N hs a && z a) : ℂ)) *
          (∏ a : Fin (2 * N), (bitSpin (z a && z (a + 1)) : ℂ))) := fun z ↦ by
    have hcoeff : (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) = (1 / 4 : ℂ) ^ N := by
      rw [ofReal_sqrt_two_inv_pow_two_mul, ← mul_pow]; norm_num
    rw [mul_assoc (∏ a : Fin (2 * N), _), ← mul_assoc (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ),
      hcoeff]
    ring
  simp_rw [hterm]
  let splitEquiv : (Fin (2 * N) → Bool) ≃ (Fin N → Bool) × (Fin N → Bool) :=
    { toFun := fun z ↦ (fun k ↦ z (evenSite k), fun k ↦ z (oddSite k))
      invFun := fun p a ↦ if a.val % 2 = 0
        then p.1 ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
        else p.2 ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
      left_inv := fun z ↦ by
        ext a; dsimp only; split_ifs with hm
        · congr 1; ext; simp [evenSite_val]; omega
        · congr 1; ext; simp [oddSite_val]; omega
      right_inv := fun p ↦ by
        ext k
        · simp [evenSite_val, Nat.mul_div_right _ (by norm_num : 0 < 2)]
        · have hm : (2 * k.val + 1) % 2 = 1 := by omega
          have hd : (2 * k.val + 1) / 2 = k.val := by omega
          simp [oddSite_val, hm, hd] }
  rw [Fintype.sum_equiv splitEquiv
    (fun z : Fin (2 * N) → Bool ↦ (1 / 4 : ℂ) ^ N *
      ((∏ a : Fin (2 * N), (bitSpin (latticeKleinEquiv N hs a && z a) : ℂ)) *
        (∏ a : Fin (2 * N), (bitSpin (z a && z (a + 1)) : ℂ))))
    (fun p : (Fin N → Bool) × (Fin N → Bool) ↦ (1 / 4 : ℂ) ^ N *
      (((∏ k : Fin N, (bitSpin (zmod2ToBool (hs k).toAdd.2 && p.1 k) : ℂ)) *
          (∏ k : Fin N, (bitSpin (zmod2ToBool (hs k).toAdd.1 && p.2 k) : ℂ))) *
        ((∏ k : Fin N, (bitSpin (p.1 k && p.2 k) : ℂ)) *
          (∏ k : Fin N, (bitSpin (p.2 k && p.1 (k + 1)) : ℂ)))))
    (fun z ↦ by
      simp only [splitEquiv, Equiv.coe_fn_mk]
      rw [prod_fin_two_mul, prod_fin_two_mul]
      simp_rw [latticeKleinEquiv_evenSite, latticeKleinEquiv_oddSite, evenSite_add_one,
        oddSite_add_one])]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin N → Bool, (∑ v : Fin N → Bool, (1 / 4 : ℂ) ^ N *
      (((∏ k : Fin N, (bitSpin (zmod2ToBool (hs k).toAdd.2 && u k) : ℂ)) *
          (∏ k : Fin N, (bitSpin (zmod2ToBool (hs k).toAdd.1 && v k) : ℂ))) *
        ((∏ k : Fin N, (bitSpin (u k && v k) : ℂ)) *
          (∏ k : Fin N, (bitSpin (v k && u (k + 1)) : ℂ))))) =
      ∏ k : Fin N, ((1 / 2 : ℂ) • pauliBasisMat (hs k))
        (finTwoEquiv.symm (u (k + 1))) (finTwoEquiv.symm (u k)) := fun u ↦ by
    have hpow : (1 / 4 : ℂ) ^ N = ∏ _k : Fin N, (1 / 4 : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_v : (∑ v : Fin N → Bool, (1 / 4 : ℂ) ^ N *
        (((∏ k : Fin N, (bitSpin (zmod2ToBool (hs k).toAdd.2 && u k) : ℂ)) *
            (∏ k : Fin N, (bitSpin (zmod2ToBool (hs k).toAdd.1 && v k) : ℂ))) *
          ((∏ k : Fin N, (bitSpin (u k && v k) : ℂ)) *
            (∏ k : Fin N, (bitSpin (v k && u (k + 1)) : ℂ))))) =
        (∏ k : Fin N, (1 / 4 : ℂ) * (bitSpin (zmod2ToBool (hs k).toAdd.2 && u k) : ℂ)) *
          ∑ v : Fin N → Bool, ∏ k : Fin N,
            (bitSpin (zmod2ToBool (hs k).toAdd.1 && v k) : ℂ) *
              (bitSpin (u k && v k) : ℂ) * (bitSpin (v k && u (k + 1)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hpow]; simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hsum_v, ← Fintype.prod_sum (fun (k : Fin N) (b : Bool) ↦
      (bitSpin (zmod2ToBool (hs k).toAdd.1 && b) : ℂ) *
        (bitSpin (u k && b) : ℂ) * (bitSpin (b && u (k + 1)) : ℂ)), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (mpsEntry_eq_sum_odd (hs k) (u k) (u (k + 1))).symm
  simp_rw [hinner]
  let hequiv : (Fin N → Bool) ≃ (Fin N → Fin 2) :=
    Equiv.piCongrRight (fun _ ↦ finTwoEquiv.symm)
  rw [Fintype.sum_equiv hequiv
    (fun u : Fin N → Bool ↦ ∏ k : Fin N, ((1 / 2 : ℂ) • pauliBasisMat (hs k))
      (finTwoEquiv.symm (u (k + 1))) (finTwoEquiv.symm (u k)))
    (fun i : Fin N → Fin 2 ↦ ∏ k : Fin N, ((1 / 2 : ℂ) • pauliBasisMat (hs k)) (i (k + 1)) (i k))
    fun u ↦ by simp [hequiv]]
  exact (trace_list_ofFn_rev_prod N fun k ↦ (1 / 2 : ℂ) • pauliBasisMat (hs k)).symm

theorem clusterRingState_eq_sum_mpsTrace (N : ℕ) [NeZero N] :
    clusterRingState N = ∑ hs : Fin N → KleinFour,
      (List.ofFn fun k : Fin N ↦ (1 / 2 : ℂ) • pauliBasisMat (hs (Fin.rev k))).prod.trace •
        latticeBasisKet hs := by
  conv_lhs => rw [eq_sum_inner_latticeBasisKet (clusterRingState N)]
  exact Finset.sum_congr rfl fun hs _ ↦ by rw [inner_latticeBasisKet_clusterRingState]

end FiniteDepthClusterState

/-! ### 5. Flux Sectors, Repaired Charges `(Q₁, Q₂)`, and Cluster Stabilizers -/

section FluxSectorsAndStabilizers

/-- Total Klein-four flux $\prod_{k \in \mathrm{Fin}\,N} h_k$ of a lattice block configuration. -/
def latticeFlux {N : ℕ} (hs : Fin N → KleinFour) : KleinFour := ∏ k : Fin N, hs k

theorem latticeFlux_def {N : ℕ} (hs : Fin N → KleinFour) :
    latticeFlux hs = ∏ k : Fin N, hs k := by rfl

/-- Lattice flux sector $\mathcal{H}_g^{\mathrm{lattice}} =
\mathrm{span}\{\,|h_1\cdots h_N\rangle : \prod_k h_k = g\,\}$ (Eq. 1156). -/
noncomputable def fluxSectorSubmodule (N : ℕ) (g : KleinFour) :
    Submodule ℂ (QubitSpace (2 * N)) :=
  Submodule.span ℂ {v | ∃ hs : Fin N → KleinFour, latticeFlux hs = g ∧ v = latticeBasisKet hs}

theorem fluxSectorSubmodule_def (N : ℕ) (g : KleinFour) :
    fluxSectorSubmodule N g = Submodule.span ℂ
      {v | ∃ hs : Fin N → KleinFour, latticeFlux hs = g ∧ v = latticeBasisKet hs} := by rfl

theorem latticeBasisKet_mem_fluxSectorSubmodule {N : ℕ} {hs : Fin N → KleinFour}
    {g : KleinFour} (h : latticeFlux hs = g) :
    latticeBasisKet hs ∈ fluxSectorSubmodule N g :=
  Submodule.subset_span ⟨hs, h, rfl⟩

theorem iSup_fluxSectorSubmodule (N : ℕ) :
    ⨆ g : KleinFour, fluxSectorSubmodule N g = ⊤ := by
  rw [eq_top_iff]; intro ψ _; rw [eq_sum_inner_latticeBasisKet ψ]
  exact Submodule.sum_mem _ fun hs _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (latticeFlux hs) (latticeBasisKet_mem_fluxSectorSubmodule rfl))

theorem inner_eq_zero_of_mem_fluxSectorSubmodule_ne {N : ℕ} {g₁ g₂ : KleinFour} (hne : g₁ ≠ g₂)
    {u v : QubitSpace (2 * N)} (hu : u ∈ fluxSectorSubmodule N g₁)
    (hv : v ∈ fluxSectorSubmodule N g₂) :
    ⟪u, v⟫_ℂ = 0 := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  | mem x hx =>
    rcases hx with ⟨hs₁, h1, rfl⟩
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
    | mem y hy =>
      rcases hy with ⟨hs₂, h2, rfl⟩
      simp [show hs₁ ≠ hs₂ from fun h ↦ hne (by rw [← h1, ← h2, h])]

theorem disjoint_fluxSectorSubmodule {N : ℕ} {g₁ g₂ : KleinFour} (hne : g₁ ≠ g₂) :
    Disjoint (fluxSectorSubmodule N g₁) (fluxSectorSubmodule N g₂) := by
  rw [disjoint_iff]; ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
  exact ⟨fun ⟨hx1, hx2⟩ ↦
      inner_self_eq_zero.mp (inner_eq_zero_of_mem_fluxSectorSubmodule_ne hne hx1 hx2),
    fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩

theorem list_ofFn_pauliBasisMat_prod {N : ℕ} (hs : Fin N → KleinFour) :
    ∃ c : ℂ, (List.ofFn fun k : Fin N ↦ (1 / 2 : ℂ) • pauliBasisMat (hs (Fin.rev k))).prod =
      c • pauliBasisMat (latticeFlux hs) := by
  induction N with
  | zero => exact ⟨1, by simp [latticeFlux_def]⟩
  | succ m ih =>
    have hrev : (fun k : Fin (m + 1) ↦ (1 / 2 : ℂ) • pauliBasisMat (hs (Fin.rev k))) =
        Fin.cons ((1 / 2 : ℂ) • pauliBasisMat (hs (Fin.last m)))
          (fun k : Fin m ↦ (1 / 2 : ℂ) • pauliBasisMat (hs (Fin.rev k).castSucc)) := by
      ext k; cases k using Fin.cases with | zero => simp | succ k => simp [Fin.rev_succ]
    obtain ⟨c, hc⟩ := ih (fun k ↦ hs k.castSucc)
    simp_rw [latticeFlux_def] at hc ⊢
    rw [hrev, List.ofFn_cons, List.prod_cons, hc, smul_mul_smul_comm, pauliBasisMat_mul,
      smul_smul, Fin.prod_univ_castSucc, mul_comm (hs (Fin.last m))]
    exact ⟨_, rfl⟩

theorem clusterRingState_mem_fluxSectorSubmodule_one (N : ℕ) [NeZero N] :
    clusterRingState N ∈ fluxSectorSubmodule N 1 := by
  rw [clusterRingState_eq_sum_mpsTrace]
  refine Submodule.sum_mem _ fun hs _ ↦ ?_
  by_cases hflux : latticeFlux hs = 1
  · exact Submodule.smul_mem _ _ (latticeBasisKet_mem_fluxSectorSubmodule hflux)
  · obtain ⟨c, hc⟩ := list_ofFn_pauliBasisMat_prod hs
    have htr0 : (pauliBasisMat (latticeFlux hs)).trace = 0 := by
      have hne : latticeFlux hs ≠ 1 := hflux
      obtain ⟨⟨a, b⟩, hab⟩ := Multiplicative.ofAdd.surjective (latticeFlux hs)
      rw [← hab] at hne ⊢
      induction a using zmod2_cases <;> induction b using zmod2_cases
      · exact absurd rfl hne
      · simp [Matrix.trace, Fin.sum_univ_two]
      · simp [Matrix.trace, Fin.sum_univ_two]
      · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    rw [hc, Matrix.trace_smul, smul_eq_mul, htr0, mul_zero, zero_smul]
    exact zero_mem _

private lemma noncommProd_pauliXOp {N : ℕ} (f : Fin N → Fin (2 * N))
    (hf : Function.Injective f) (s : Finset (Fin N)) (ψ : QubitSpace (2 * N))
    (x : Fin (2 * N) → Bool) :
    (s.noncommProd (fun k ↦ pauliXOp (f k))
      (fun _ _ _ _ _ ↦ commute_pauliXOp _ _) ψ).ofLp x =
      ψ.ofLp (fun a ↦ if ∃ k ∈ s, f k = a then !x a else x a) := by
  suffices h : ∀ (s : Finset (Fin N))
      (comm : (s : Set (Fin N)).Pairwise (Function.onFun Commute fun k ↦ pauliXOp (f k)))
      (x : Fin (2 * N) → Bool),
      (s.noncommProd (fun k ↦ pauliXOp (f k)) comm ψ).ofLp x =
        ψ.ofLp (fun a ↦ if ∃ k ∈ s, f k = a then !x a else x a) from
    h s (fun _ _ _ _ _ ↦ commute_pauliXOp _ _) x
  intro s comm x; classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [Finset.noncommProd_empty]
  | insert k s hk ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, mul_apply_eq_comp, pauliXOp_apply, ih]
    refine congrArg ψ.ofLp (funext fun a ↦ ?_)
    by_cases ha : f k = a
    · subst ha
      have hnot : ¬ ∃ k' ∈ s, f k' = f k := by
        rintro ⟨k', hk', heq⟩; exact hk (hf heq ▸ hk')
      simp [bitFlip_same, hnot, Finset.mem_insert]
    · simp only [bitFlip_ne x (Ne.symm ha), Finset.mem_insert, exists_eq_or_imp, ha, false_or]

/-- Repaired global SPT symmetry charge $Q_1 = \prod_{k=0}^{N-1} X_{2k}$ (fixing Eq. 1163). -/
def chargeQ1 (N : ℕ) : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (Finset.univ : Finset (Fin N)).noncommProd (fun k ↦ pauliXOp (evenSite k))
    (fun _ _ _ _ _ ↦ commute_pauliXOp _ _)

/-- Repaired global SPT symmetry charge $Q_2 = \prod_{k=0}^{N-1} X_{2k+1}$ (fixing Eq. 1164). -/
def chargeQ2 (N : ℕ) : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (Finset.univ : Finset (Fin N)).noncommProd (fun k ↦ pauliXOp (oddSite k))
    (fun _ _ _ _ _ ↦ commute_pauliXOp _ _)

theorem chargeQ1_def (N : ℕ) :
    chargeQ1 N = (Finset.univ : Finset (Fin N)).noncommProd (fun k ↦ pauliXOp (evenSite k))
      (fun _ _ _ _ _ ↦ commute_pauliXOp _ _) := by rfl

theorem chargeQ2_def (N : ℕ) :
    chargeQ2 N = (Finset.univ : Finset (Fin N)).noncommProd (fun k ↦ pauliXOp (oddSite k))
      (fun _ _ _ _ _ ↦ commute_pauliXOp _ _) := by rfl

@[simp] theorem chargeQ1_apply {N : ℕ} (ψ : QubitSpace (2 * N)) (x : Fin (2 * N) → Bool) :
    (chargeQ1 N ψ).ofLp x = ψ.ofLp (fun a ↦ if a.val % 2 = 0 then !x a else x a) := by
  rw [chargeQ1_def, noncommProd_pauliXOp evenSite evenSite_injective]
  refine congrArg ψ.ofLp (funext fun a ↦ ?_)
  have hiff : (∃ k : Fin N, evenSite k = a) ↔ a.val % 2 = 0 := by
    constructor
    · rintro ⟨k, rfl⟩; simp [evenSite_val]
    · intro hm; refine ⟨⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩, ?_⟩
      ext; simp [evenSite_val]; omega
  simp only [Finset.mem_univ, true_and, hiff]

@[simp] theorem chargeQ2_apply {N : ℕ} (ψ : QubitSpace (2 * N)) (x : Fin (2 * N) → Bool) :
    (chargeQ2 N ψ).ofLp x = ψ.ofLp (fun a ↦ if a.val % 2 = 1 then !x a else x a) := by
  rw [chargeQ2_def, noncommProd_pauliXOp oddSite oddSite_injective]
  refine congrArg ψ.ofLp (funext fun a ↦ ?_)
  have hiff : (∃ k : Fin N, oddSite k = a) ↔ a.val % 2 = 1 := by
    constructor
    · rintro ⟨k, rfl⟩; simp [oddSite_val]
    · intro hm; refine ⟨⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩, ?_⟩
      ext; simp [oddSite_val]; omega
  simp only [Finset.mem_univ, true_and, hiff]

private lemma bitSpin_zmod2ToBool_add (x y : ZMod 2) :
    bitSpin (zmod2ToBool (x + y)) = bitSpin (zmod2ToBool x) * bitSpin (zmod2ToBool y) := by
  induction x using zmod2_cases <;> induction y using zmod2_cases <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

private lemma bitSpin_zmod2ToBool_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (bitSpin (zmod2ToBool (∑ i ∈ s, f i)) : ℂ) =
      ∏ i ∈ s, (bitSpin (zmod2ToBool (f i)) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSpin_zmod2ToBool_add,
      Complex.ofReal_mul, ih]

theorem chargeQ1_latticeBasisKet {N : ℕ} (hs : Fin N → KleinFour) :
    chargeQ1 N (latticeBasisKet hs) =
      (bitSpin (zmod2ToBool (latticeFlux hs).toAdd.2) : ℂ) • latticeBasisKet hs := by
  ext x
  simp only [chargeQ1_apply, latticeBasisKet_def, xBasisKet_apply, PiLp.smul_apply, smul_eq_mul]
  rw [prod_fin_two_mul,
    prod_fin_two_mul (fun a ↦ (bitSpin (latticeKleinEquiv N hs a && x a) : ℂ))]
  have h1 : ∀ k : Fin N, (bitSpin (latticeKleinEquiv N hs (evenSite k) &&
        (if (evenSite k).val % 2 = 0 then !x (evenSite k) else x (evenSite k))) : ℂ) =
      (bitSpin (zmod2ToBool (hs k).toAdd.2) : ℂ) *
        (bitSpin (latticeKleinEquiv N hs (evenSite k) && x (evenSite k)) : ℂ) := fun k ↦ by
    simp [evenSite_val, bitSpin_and_not]
  have h2 : ∀ k : Fin N, (if (oddSite k).val % 2 = 0 then !x (oddSite k) else x (oddSite k)) =
      x (oddSite k) := fun k ↦ ite_eq_right_iff.mpr (fun h ↦ by rw [oddSite_val] at h; omega)
  simp_rw [h1, h2, Finset.prod_mul_distrib, ← bitSpin_zmod2ToBool_sum]
  simp only [latticeFlux_def, toAdd_prod, Prod.snd_sum]; ring

theorem chargeQ2_latticeBasisKet {N : ℕ} (hs : Fin N → KleinFour) :
    chargeQ2 N (latticeBasisKet hs) =
      (bitSpin (zmod2ToBool (latticeFlux hs).toAdd.1) : ℂ) • latticeBasisKet hs := by
  ext x
  simp only [chargeQ2_apply, latticeBasisKet_def, xBasisKet_apply, PiLp.smul_apply, smul_eq_mul]
  rw [prod_fin_two_mul,
    prod_fin_two_mul (fun a ↦ (bitSpin (latticeKleinEquiv N hs a && x a) : ℂ))]
  have h1 : ∀ k : Fin N, (if (evenSite k).val % 2 = 1 then !x (evenSite k) else x (evenSite k)) =
      x (evenSite k) := fun k ↦ ite_eq_right_iff.mpr (fun h ↦ by rw [evenSite_val] at h; omega)
  have h2 : ∀ k : Fin N, (bitSpin (latticeKleinEquiv N hs (oddSite k) &&
        (if (oddSite k).val % 2 = 1 then !x (oddSite k) else x (oddSite k))) : ℂ) =
      (bitSpin (zmod2ToBool (hs k).toAdd.1) : ℂ) *
        (bitSpin (latticeKleinEquiv N hs (oddSite k) && x (oddSite k)) : ℂ) := fun k ↦ by
    have hm : (oddSite k).val % 2 = 1 := by rw [oddSite_val]; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), latticeKleinEquiv_oddSite,
      bitSpin_and_not, Complex.ofReal_mul]
  simp_rw [h1, h2, Finset.prod_mul_distrib, ← bitSpin_zmod2ToBool_sum]
  simp only [latticeFlux_def, toAdd_prod, Prod.fst_sum]; ring

private lemma fluxSector_eigenvector {N : ℕ} {g : KleinFour} {c : ℂ}
    (Q : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N))
    (hlat : ∀ hs : Fin N → KleinFour, latticeFlux hs = g →
      Q (latticeBasisKet hs) = c • latticeBasisKet hs)
    {ψ : QubitSpace (2 * N)} (hψ : ψ ∈ fluxSectorSubmodule N g) : Q ψ = c • ψ := by
  induction hψ using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
  | smul a _ _ h1 => rw [map_smul, h1, smul_comm]
  | mem _ hx => rcases hx with ⟨hs, rfl, rfl⟩; exact hlat hs rfl

theorem chargeQ1_fluxSector {N : ℕ} {g : KleinFour} {ψ : QubitSpace (2 * N)}
    (hψ : ψ ∈ fluxSectorSubmodule N g) :
    chargeQ1 N ψ = (bitSpin (zmod2ToBool g.toAdd.2) : ℂ) • ψ :=
  fluxSector_eigenvector (chargeQ1 N) (fun hs h ↦ h ▸ chargeQ1_latticeBasisKet hs) hψ

theorem chargeQ2_fluxSector {N : ℕ} {g : KleinFour} {ψ : QubitSpace (2 * N)}
    (hψ : ψ ∈ fluxSectorSubmodule N g) :
    chargeQ2 N ψ = (bitSpin (zmod2ToBool g.toAdd.1) : ℂ) • ψ :=
  fluxSector_eigenvector (chargeQ2 N) (fun hs h ↦ h ▸ chargeQ2_latticeBasisKet hs) hψ

/-- Cluster stabilizer $K_a = Z_{a-1} X_a Z_{a+1}$ on a periodic $2N$-qubit ring. -/
def clusterStabilizer (N : ℕ) [NeZero N] (a : Fin (2 * N)) :
    QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  pauliZOp (a - 1) ∘ₗ pauliXOp a ∘ₗ pauliZOp (a + 1)

theorem clusterStabilizer_def (N : ℕ) [NeZero N] (a : Fin (2 * N)) :
    clusterStabilizer N a = pauliZOp (a - 1) ∘ₗ pauliXOp a ∘ₗ pauliZOp (a + 1) := by rfl

/-- Cluster Hamiltonian $H = \sum_{a \in \mathrm{Fin}(2N)} Z_{a-1} X_a Z_{a+1}$ (Eq. 1170). -/
def clusterHamiltonian (N : ℕ) [NeZero N] : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  ∑ a : Fin (2 * N), clusterStabilizer N a

theorem clusterHamiltonian_def (N : ℕ) [NeZero N] :
    clusterHamiltonian N = ∑ a : Fin (2 * N), clusterStabilizer N a := by rfl

private lemma fin_add_one_ne {N : ℕ} [NeZero N] (a : Fin (2 * N)) : a + 1 ≠ a := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (h.trans (add_zero a).symm))
  have h2N : 1 < 2 * N := by have := NeZero.pos N; omega
  simp [Nat.mod_eq_of_lt h2N] at hv

private lemma fin_sub_one_ne {N : ℕ} [NeZero N] (a : Fin (2 * N)) : a - 1 ≠ a := by
  intro h; exact fin_add_one_ne (a - 1) (by rw [sub_add_cancel, h])

private lemma fin_sub_one_mod_two {N : ℕ} [NeZero N] (a : Fin (2 * N)) :
    (a - 1).val % 2 = (a + 1).val % 2 := by
  have h2N : 0 < 2 * N := by have := NeZero.pos N; omega
  have hadd : ∀ b : Fin (2 * N), (b + 1).val % 2 = (b.val + 1) % 2 := fun b ↦ by
    change ((b.val + 1 % (2 * N)) % (2 * N)) % 2 = (b.val + 1) % 2
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * N)]
    exact Nat.mod_mod_of_dvd (b.val + 1) (dvd_mul_right 2 N)
  have h1 := hadd a; have h2 := hadd (a - 1); rw [sub_add_cancel] at h2; omega

@[simp] theorem clusterStabilizer_apply {N : ℕ} [NeZero N] (a : Fin (2 * N))
    (ψ : QubitSpace (2 * N)) (x : Fin (2 * N) → Bool) :
    (clusterStabilizer N a ψ).ofLp x =
      (bitSpin (x (a - 1)) : ℂ) * (bitSpin (x (a + 1)) : ℂ) * ψ.ofLp (bitFlip a x) := by
  rw [clusterStabilizer_def, LinearMap.comp_apply, LinearMap.comp_apply, pauliZOp_apply,
    pauliXOp_apply, pauliZOp_apply, bitFlip_ne x (fin_add_one_ne a)]; ring

theorem siteBlockLeftRep_comp_siteBlockRightRep_succ_01 {N : ℕ} [NeZero N] (k : Fin N) :
    siteBlockLeftRep k (Multiplicative.ofAdd (0, 1)) ∘ₗ
        siteBlockRightRep (k + 1) (Multiplicative.ofAdd (0, 1)) =
      clusterStabilizer N (oddSite k) := by
  have hsub : oddSite k - 1 = evenSite k := (eq_sub_of_add_eq (evenSite_add_one k)).symm
  have hadd : oddSite k + 1 = evenSite (k + 1) := oddSite_add_one k
  simp only [siteBlockLeftRep_def, siteBlockRightRep_def, clusterStabilizer_def, toAdd_ofAdd,
    ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, LinearMap.comp_id, LinearMap.id_comp, hsub,
    hadd, LinearMap.comp_assoc]

theorem siteBlockLeftRep_comp_siteBlockRightRep_succ_10 {N : ℕ} [NeZero N] (k : Fin N) :
    siteBlockLeftRep k (Multiplicative.ofAdd (1, 0)) ∘ₗ
        siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 0)) =
      clusterStabilizer N (evenSite (k + 1)) := by
  have hsub : evenSite (k + 1) - 1 = oddSite k := (eq_sub_of_add_eq (oddSite_add_one k)).symm
  have hadd : evenSite (k + 1) + 1 = oddSite (k + 1) := evenSite_add_one (k + 1)
  simp only [siteBlockLeftRep_def, siteBlockRightRep_def, clusterStabilizer_def, toAdd_ofAdd,
    ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, LinearMap.comp_id, LinearMap.id_comp, hsub,
    hadd]

theorem siteBlockLeftRep_comp_siteBlockRightRep_succ_11 {N : ℕ} [NeZero N] (k : Fin N) :
    siteBlockLeftRep k (Multiplicative.ofAdd (1, 1)) ∘ₗ
        siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 1)) =
      clusterStabilizer N (oddSite k) ∘ₗ clusterStabilizer N (evenSite (k + 1)) := by
  have h01 : siteBlockLeftRep k (Multiplicative.ofAdd (1, 1)) =
      -(siteBlockLeftRep k (Multiplicative.ofAdd (0, 1)) ∘ₗ
        siteBlockLeftRep k (Multiplicative.ofAdd (1, 0))) := by
    rw [siteBlockLeftRep_comp]; simp [kleinFourCocycle_ofAdd, ← ofAdd_add]
  have h10 : siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 1)) =
      -(siteBlockRightRep (k + 1) (Multiplicative.ofAdd (0, 1)) ∘ₗ
        siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 0))) := by
    rw [siteBlockRightRep_comp]; simp [kleinFourCocycle_ofAdd, ← ofAdd_add]
  calc siteBlockLeftRep k (Multiplicative.ofAdd (1, 1)) ∘ₗ
        siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 1))
      = siteBlockLeftRep k (Multiplicative.ofAdd (0, 1)) ∘ₗ
          ((siteBlockLeftRep k (Multiplicative.ofAdd (1, 0)) ∘ₗ
            siteBlockRightRep (k + 1) (Multiplicative.ofAdd (0, 1))) ∘ₗ
            siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 0))) := by
        rw [h01, h10, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
        simp only [LinearMap.comp_assoc]
    _ = (siteBlockLeftRep k (Multiplicative.ofAdd (0, 1)) ∘ₗ
          siteBlockRightRep (k + 1) (Multiplicative.ofAdd (0, 1))) ∘ₗ
        (siteBlockLeftRep k (Multiplicative.ofAdd (1, 0)) ∘ₗ
          siteBlockRightRep (k + 1) (Multiplicative.ofAdd (1, 0))) := by
        rw [siteBlockLeftRep_comm_siteBlockRightRep]
        simp only [LinearMap.comp_assoc]
    _ = _ := by
        rw [siteBlockLeftRep_comp_siteBlockRightRep_succ_01,
          siteBlockLeftRep_comp_siteBlockRightRep_succ_10]

private lemma parityX_commute_clusterStabilizer {N : ℕ} [NeZero N] (r : ℕ) (a : Fin (2 * N))
    (Q : QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N))
    (hQ : ∀ (ψ : QubitSpace (2 * N)) (x : Fin (2 * N) → Bool),
      (Q ψ).ofLp x = ψ.ofLp (fun b ↦ if b.val % 2 = r then !x b else x b)) :
    Q ∘ₗ clusterStabilizer N a = clusterStabilizer N a ∘ₗ Q := by
  ext ψ x
  simp only [LinearMap.comp_apply, hQ, clusterStabilizer_apply]
  have hflip : bitFlip a (fun b ↦ if b.val % 2 = r then !x b else x b) =
      fun b ↦ if b.val % 2 = r then !(bitFlip a x b) else bitFlip a x b := by
    ext b; by_cases hb : b = a
    · subst hb; by_cases hm : b.val % 2 = r <;> simp [hm, bitFlip_same]
    · simp [bitFlip_ne _ hb]
  rw [hflip]
  have hsgn : (bitSpin (if (a - 1).val % 2 = r then !x (a - 1) else x (a - 1)) : ℂ) *
      (bitSpin (if (a + 1).val % 2 = r then !x (a + 1) else x (a + 1)) : ℂ) =
      (bitSpin (x (a - 1)) : ℂ) * (bitSpin (x (a + 1)) : ℂ) := by
    rw [fin_sub_one_mod_two a]
    by_cases hm : (a + 1).val % 2 = r <;> simp [hm, mul_neg, neg_mul, neg_neg]
  rw [hsgn]

theorem commute_chargeQ1_clusterStabilizer {N : ℕ} [NeZero N] (a : Fin (2 * N)) :
    chargeQ1 N ∘ₗ clusterStabilizer N a = clusterStabilizer N a ∘ₗ chargeQ1 N :=
  parityX_commute_clusterStabilizer 0 a (chargeQ1 N) chargeQ1_apply

theorem commute_chargeQ2_clusterStabilizer {N : ℕ} [NeZero N] (a : Fin (2 * N)) :
    chargeQ2 N ∘ₗ clusterStabilizer N a = clusterStabilizer N a ∘ₗ chargeQ2 N :=
  parityX_commute_clusterStabilizer 1 a (chargeQ2 N) chargeQ2_apply

theorem commute_chargeQ1_clusterHamiltonian (N : ℕ) [NeZero N] :
    chargeQ1 N ∘ₗ clusterHamiltonian N = clusterHamiltonian N ∘ₗ chargeQ1 N := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [clusterHamiltonian_def, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦
    DFunLike.congr_fun (commute_chargeQ1_clusterStabilizer a) ψ

theorem commute_chargeQ2_clusterHamiltonian (N : ℕ) [NeZero N] :
    chargeQ2 N ∘ₗ clusterHamiltonian N = clusterHamiltonian N ∘ₗ chargeQ2 N := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [clusterHamiltonian_def, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦
    DFunLike.congr_fun (commute_chargeQ2_clusterStabilizer a) ψ

theorem clusterRingCZ_conj_pauliXOp {N : ℕ} [NeZero N] (a : Fin (2 * N)) :
    clusterRingCZ N ∘ₗ pauliXOp a ∘ₗ clusterRingCZ N = clusterStabilizer N a := by
  ext ψ x
  rw [clusterRingCZ_eq_diagBasisOp]
  simp only [LinearMap.comp_apply, diagBasisOp_apply, pauliXOp_apply, clusterStabilizer_apply,
    Complex.ofReal_prod]
  have hprod : (∏ b : Fin (2 * N), (bitSpin (x b && x (b + 1)) : ℂ)) *
      (∏ b : Fin (2 * N), (bitSpin (bitFlip a x b && bitFlip a x (b + 1)) : ℂ)) =
      (bitSpin (x (a - 1)) : ℂ) * (bitSpin (x (a + 1)) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    have hfactor : ∀ b : Fin (2 * N),
        (bitSpin (x b && x (b + 1)) : ℂ) *
          (bitSpin (bitFlip a x b && bitFlip a x (b + 1)) : ℂ) =
        if b = a then (bitSpin (x (a + 1)) : ℂ)
        else if b = a - 1 then (bitSpin (x (a - 1)) : ℂ) else 1 := fun b ↦ by
      split_ifs with hba hb1
      · subst hba
        simp only [bitFlip_same, bitFlip_ne _ (fin_add_one_ne b), ← Complex.ofReal_mul]
        cases x b <;> cases x (b + 1) <;> simp
      · subst hb1
        simp only [sub_add_cancel, bitFlip_ne _ (fin_sub_one_ne a), bitFlip_same,
          ← Complex.ofReal_mul]
        cases x (a - 1) <;> cases x a <;> simp
      · have hb1' : b + 1 ≠ a := fun h ↦ hb1 (eq_sub_of_add_eq h)
        simp [bitFlip_ne _ hba, bitFlip_ne _ hb1', ← Complex.ofReal_mul]
    simp_rw [hfactor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨fin_sub_one_ne a, Finset.mem_univ _⟩),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (fin_sub_one_ne a)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hones : (∏ b ∈ (Finset.univ.erase a).erase (a - 1),
        (if b = a then (bitSpin (x (a + 1)) : ℂ)
          else if b = a - 1 then (bitSpin (x (a - 1)) : ℂ) else 1)) = 1 := by
      refine Finset.prod_eq_one fun b hb ↦ ?_
      simp only [Finset.mem_erase] at hb
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb.2.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb.1)]
    rw [hones, mul_one, mul_comm]
  rw [← mul_assoc, hprod]

theorem clusterStabilizer_clusterRingState (N : ℕ) [NeZero N] (a : Fin (2 * N)) :
    clusterStabilizer N a (clusterRingState N) = clusterRingState N := by
  rw [← clusterRingCZ_conj_pauliXOp a, clusterRingState_def, LinearMap.comp_apply,
    LinearMap.comp_apply, ← LinearMap.comp_apply (clusterRingCZ N) (clusterRingCZ N),
    DFunLike.congr_fun (clusterRingCZ_comp_self N), LinearMap.id_apply, pauliXOp_xBasisKet,
    bitSpin_false, Complex.ofReal_one, one_smul]

theorem clusterHamiltonian_clusterRingState (N : ℕ) [NeZero N] :
    clusterHamiltonian N (clusterRingState N) = ((2 * N : ℕ) : ℂ) • clusterRingState N := by
  rw [clusterHamiltonian_def, LinearMap.sum_apply]
  simp_rw [clusterStabilizer_clusterRingState, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

end FluxSectorsAndStabilizers

end Papers.arxiv_2312_00605
