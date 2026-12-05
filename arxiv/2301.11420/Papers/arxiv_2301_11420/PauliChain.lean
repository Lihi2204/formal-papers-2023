module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11420.Defs

/-!
# Pauli Operators and the Alternating `XX`/`ZZ` Spin Chain

This module defines the single-qubit Pauli operators `pauliX`, `pauliY`, `pauliZ`, the 1D path
graph `pathGraph`, the alternating 2-local `XX`/`ZZ` chain Hamiltonian `chainHamiltonian`, and
the anticommuting Majorana-like Pauli strings `chainMajorana` used to establish the exact
Heisenberg dynamics for the counterexample to the literal printed eq. (10) (`main.tex:167`) and
non-vacuity witnesses for the main theorems of `arXiv:2301.11420`.

## Main definitions

* `Papers.arxiv_2301_11420.pauliX`, `pauliY`, `pauliZ`: single-qubit Pauli operators.
* `Papers.arxiv_2301_11420.pathGraph`: 1D path graph on `Fin n`.
* `Papers.arxiv_2301_11420.chainHamiltonian`, `chainMajorana`: alternating `XX`/`ZZ` chain
  Hamiltonian and its anticommuting Majorana basis.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2301_11420

/-- Associative-ring commutator `[X, Y] = X * Y - Y * X`. -/
def opComm {R : Type*} [Ring R] (X Y : R) : R := X * Y - Y * X

/-- Pointwise formula for `opComm`. -/
theorem opComm_eq {R : Type*} [Ring R] (X Y : R) : opComm X Y = X * Y - Y * X := by
  unfold opComm; rfl

/-- Scalar multiplication in the right slot of `opComm`. -/
theorem opComm_smul_right {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (c : ℂ) (X Y : R) :
    opComm X (c • Y) = c • opComm X Y := by
  simp only [opComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Commutator vanishes for commuting elements. -/
theorem opComm_eq_zero_of_commute {R : Type*} [Ring R] {X Y : R} (h : Commute X Y) :
    opComm X Y = 0 :=
  sub_eq_zero.mpr h.eq

/-- Commutator distributes over finite sums in the left slot. -/
theorem opComm_sum_left {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → R) (Y : R) :
    opComm (∑ i ∈ s, f i) Y = ∑ i ∈ s, opComm (f i) Y := by
  simp only [opComm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Single-qubit Pauli `X` operator. -/
noncomputable def pauliX : SingleQubitOp :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun y x : Bool ↦ if y = !x then (1 : ℂ) else 0)

/-- Single-qubit Pauli `Y` operator. -/
noncomputable def pauliY : SingleQubitOp :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun y x : Bool ↦
    if y = false ∧ x = true then -Complex.I else if y = true ∧ x = false then Complex.I else 0)

/-- Single-qubit Pauli `Z` operator. -/
noncomputable def pauliZ : SingleQubitOp :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun y x : Bool ↦ if y = x then (if y then -1 else 1) else 0)

/-- Matrix entries of `pauliX`. -/
theorem toMatrix_pauliX (y x : Bool) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm pauliX y x = if y = !x then (1 : ℂ) else 0 := by
  simp [pauliX]

/-- Matrix entries of `pauliZ`. -/
theorem toMatrix_pauliZ (y x : Bool) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm pauliZ y x =
      if y = x then (if y then (-1 : ℂ) else 1) else 0 := by
  simp [pauliZ]

theorem pauliX_isSelfAdjoint : IsSelfAdjoint pauliX := by
  change star pauliX = pauliX
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, map_star, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp

theorem pauliY_isSelfAdjoint : IsSelfAdjoint pauliY := by
  change star pauliY = pauliY
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliY, map_star, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp

theorem pauliZ_isSelfAdjoint : IsSelfAdjoint pauliZ := by
  change star pauliZ = pauliZ
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliZ, map_star, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, map_mul, map_one, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliY, map_mul, map_one, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliZ, map_mul, map_one, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

theorem norm_pauliX : ‖pauliX‖ = 1 := by
  have h := pauliX_isSelfAdjoint.norm_mul_self
  rw [pauliX_mul_self, norm_one] at h
  nlinarith [norm_nonneg pauliX]

theorem norm_pauliY : ‖pauliY‖ = 1 := by
  have h := pauliY_isSelfAdjoint.norm_mul_self
  rw [pauliY_mul_self, norm_one] at h
  nlinarith [norm_nonneg pauliY]

theorem norm_pauliZ : ‖pauliZ‖ = 1 := by
  have h := pauliZ_isSelfAdjoint.norm_mul_self
  rw [pauliZ_mul_self, norm_one] at h
  nlinarith [norm_nonneg pauliZ]

private theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, pauliY, pauliZ, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

private theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, pauliY, pauliZ, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

private theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, pauliY, pauliZ, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

private theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, pauliY, pauliZ, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

private theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, pauliY, pauliZ, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

private theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [pauliX, pauliY, pauliZ, map_mul, map_smul, StarAlgEquiv.symm_apply_apply]
  ext y x; cases y <;> cases x <;> simp [Matrix.mul_apply]

/-- The 1D path graph on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `pathGraph`. -/
theorem pathGraph_adj (n : ℕ) (i j : Fin n) :
    (pathGraph n).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  unfold pathGraph; rfl

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun i j ↦ decidable_of_iff' _ (pathGraph_adj n i j)

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val = v.val + 1 ∨ v.val = w.val + 1
  have hsub : (pathGraph n).neighborFinset v ⊆ s := by
    intro w hw
    have hadj : (pathGraph n).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  have hcard : s.card ≤ 2 := by
    have hsplit : s ⊆ (Finset.univ.filter fun w : Fin n ↦ w.val = v.val + 1) ∪
        (Finset.univ.filter fun w : Fin n ↦ v.val = w.val + 1) := by
      intro w hw; simp only [s, Finset.mem_filter, Finset.mem_union] at hw ⊢; tauto
    have hc1 : (Finset.univ.filter fun w : Fin n ↦ w.val = v.val + 1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter] at ha hb; exact Fin.ext (by omega)
    have hc2 : (Finset.univ.filter fun w : Fin n ↦ v.val = w.val + 1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter] at ha hb; exact Fin.ext (by omega)
    exact (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans (by omega))
  exact (Finset.card_le_card hsub).trans hcard

/-- Graph extended distance from `0` to `k` on `pathGraph (n + 1)` equals `k`. -/
private theorem edist_pathGraph_zero (n : ℕ) (k : Fin (n + 1)) :
    (pathGraph (n + 1)).edist 0 k = (k.val : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · -- Construct explicit walk of length `k.val` from `0` to `k`.
    suffices ∀ m (hm : m < n + 1), (pathGraph (n + 1)).edist 0 ⟨m, hm⟩ ≤ (m : ℕ∞) from
      this k.val k.isLt
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < n + 1 := by omega
      have hadj : (pathGraph (n + 1)).Adj ⟨m, hm'⟩ ⟨m + 1, hm⟩ := Or.inl rfl
      calc
        (pathGraph (n + 1)).edist 0 ⟨m + 1, hm⟩
          ≤ (pathGraph (n + 1)).edist 0 ⟨m, hm'⟩ +
              (pathGraph (n + 1)).edist ⟨m, hm'⟩ ⟨m + 1, hm⟩ := SimpleGraph.edist_triangle
        _ ≤ (m : ℕ∞) + 1 := by
          rw [(pathGraph (n + 1)).edist_eq_one_iff_adj.mpr hadj]
          gcongr
          exact ih hm'
        _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · -- Every walk from `0` to `k` has length at least `k.val`.
    have hwalk : ∀ {a b : Fin (n + 1)} (p : (pathGraph (n + 1)).Walk a b),
        (b.val : ℤ) - (a.val : ℤ) ≤ (p.length : ℤ) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons u v w huv p ih =>
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        rcases (pathGraph_adj (n + 1) u v).mp huv with h | h <;> omega
    rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro d ⟨p, rfl⟩
    have hp := hwalk p
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hp
    dsimp only
    exact_mod_cast (show k.val ≤ p.length by omega)

/-- The `L`-ball around `0` in `pathGraph (L + 2)` consists of all vertices except
`Fin.last (L + 1)`. -/
theorem graphBall_pathGraph_zero (L : ℕ) :
    graphBall (pathGraph (L + 2)) L {0} = Finset.univ.erase (Fin.last (L + 1)) := by
  ext v
  rw [mem_graphBall_iff, Finset.mem_erase]
  simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_univ, and_true,
    edist_pathGraph_zero (L + 1) v]
  rw [ne_eq, Fin.ext_iff, Fin.val_last]
  constructor
  · intro h hlast
    have hv : v.val ≤ L := by exact_mod_cast h
    omega
  · intro hne
    have hv : v.val ≤ L := by omega
    exact_mod_cast hv

/-- Alternating 2-local `XX`/`ZZ` chain Hamiltonian on `pathGraph (L + 2)`. -/
noncomputable def chainEdgeOp (L : ℕ) (e : Sym2 (Fin (L + 2))) : QubitOp e.toFinset :=
  let P (j : ℕ) : SingleQubitOp := if j % 2 = 0 then pauliX else pauliZ
  let j := if h : e.toFinset.Nonempty then (e.toFinset.min' h).val else 0
  tensorObservable (fun _ : e.toFinset ↦ P j)

theorem chainEdgeOp_isSelfAdjoint (L : ℕ) (e : Sym2 (Fin (L + 2))) :
    IsSelfAdjoint (chainEdgeOp L e) := by
  unfold chainEdgeOp
  refine isSelfAdjoint_tensorObservable fun _ ↦ ?_
  dsimp only
  split_ifs <;> first | exact pauliX_isSelfAdjoint | exact pauliZ_isSelfAdjoint

private theorem embedOp_chainEdgeOp_eq (L : ℕ) {j : ℕ} (hj : j ≤ L) :
    let u : Fin (L + 2) := ⟨j, by omega⟩
    let v : Fin (L + 2) := ⟨j + 1, by omega⟩
    let P : SingleQubitOp := if j % 2 = 0 then pauliX else pauliZ
    embedOp (s(u, v) : Sym2 (Fin (L + 2))).toFinset (chainEdgeOp L s(u, v)) =
      embedSingle u P * embedSingle v P := by
  intro u v P
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hmin : (s(u, v) : Sym2 (Fin (L + 2))).toFinset.min'
      ⟨u, by simp [Sym2.mem_toFinset]⟩ = u := by
    refine le_antisymm (Finset.min'_le _ u (by simp [Sym2.mem_toFinset])) ?_
    refine Finset.le_min' _ _ _ fun w hw ↦ ?_
    have hcases : w = u ∨ w = v := by simpa [Sym2.mem_toFinset] using hw
    rcases hcases with rfl | rfl
    · exact le_rfl
    · simp only [Fin.le_iff_val_le_val, u, v]; omega
  let u' : (s(u, v) : Sym2 (Fin (L + 2))).toFinset := ⟨u, by simp [Sym2.mem_toFinset]⟩
  let v' : (s(u, v) : Sym2 (Fin (L + 2))).toFinset := ⟨v, by simp [Sym2.mem_toFinset]⟩
  have hu'v' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  have hlist_nodup : ([u', v'] : List _).Nodup := by simp [hu'v']
  have hlist_mem : ∀ w : (s(u, v) : Sym2 (Fin (L + 2))).toFinset, w ∈ ([u', v'] : List _) := by
    rintro ⟨w, hw⟩
    have hcases : w = u ∨ w = v := by simpa [Sym2.mem_toFinset] using hw
    rcases hcases with rfl | rfl <;> simp [u', v']
  have hprod : chainEdgeOp L s(u, v) = embedSingle u' P * embedSingle v' P := by
    have h1 := tensorObservable_eq_list_prod
      (fun _ : (s(u, v) : Sym2 (Fin (L + 2))).toFinset ↦ P) [u', v'] hlist_nodup hlist_mem
    have hne : (s(u, v) : Sym2 (Fin (L + 2))).toFinset.Nonempty :=
      ⟨u, by simp [Sym2.mem_toFinset]⟩
    have h2 : chainEdgeOp L s(u, v) =
        tensorObservable (fun _ : (s(u, v) : Sym2 (Fin (L + 2))).toFinset ↦ P) := by
      unfold chainEdgeOp
      rw [dite_eq_left hne, hmin]
    rw [h2, h1]
    simp
  rw [hprod, map_mul, embedOp_embedSingle, embedOp_embedSingle]

/-- The alternating `XX`/`ZZ` `LocalHamiltonian` on `pathGraph (L + 2)` with unit couplings. -/
noncomputable def chainHamiltonian (L : ℕ) : LocalHamiltonian (pathGraph (L + 2)) where
  coeff := fun _ _ ↦ 1
  term := chainEdgeOp L
  hermitian := fun e _ ↦ chainEdgeOp_isSelfAdjoint L e
  continuous_coeff := fun _ _ ↦ continuous_const

/-- Edge operator of `chainHamiltonian L`. -/
theorem chainHamiltonian_edgeOp (L : ℕ) (e : Sym2 (Fin (L + 2))) (t : ℝ) :
    (chainHamiltonian L).edgeOp e t = embedOp e.toFinset (chainEdgeOp L e) := by
  rw [LocalHamiltonian.edgeOp_eq]
  simp [chainHamiltonian]

theorem chainHamiltonian_edgeOp_norm (L : ℕ) {e : Sym2 (Fin (L + 2))}
    (he : e ∈ (pathGraph (L + 2)).edgeFinset) (t : ℝ) :
    ‖(chainHamiltonian L).edgeOp e t‖ ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (pathGraph (L + 2)).Adj u v := by
      simpa using (pathGraph (L + 2)).mem_edgeFinset.mp he
    have hcase : ∃ j : ℕ, ∃ hj : j ≤ L,
        s(u, v) = s((⟨j, by omega⟩ : Fin (L + 2)), (⟨j + 1, by omega⟩ : Fin (L + 2))) := by
      rcases (pathGraph_adj (L + 2) u v).mp huv with h | h
      · refine ⟨u.val, by omega, ?_⟩
        congr 1
        exact Fin.ext h.symm
      · refine ⟨v.val, by omega, ?_⟩
        rw [Sym2.eq_swap]
        congr 1
        exact Fin.ext h.symm
    obtain ⟨j, hj, heq⟩ := hcase
    rw [heq, chainHamiltonian_edgeOp, embedOp_chainEdgeOp_eq L hj]
    let u₀ : Fin (L + 2) := ⟨j, by omega⟩
    let v₀ : Fin (L + 2) := ⟨j + 1, by omega⟩
    let P : SingleQubitOp := if j % 2 = 0 then pauliX else pauliZ
    calc
      ‖embedSingle u₀ P * embedSingle v₀ P‖
        ≤ ‖embedSingle u₀ P‖ * ‖embedSingle v₀ P‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by
        simp only [norm_embedSingle, P]
        split_ifs <;> simp [norm_pauliX, norm_pauliZ]
      _ = 1 := one_mul 1

/-- Majorana-like anticommuting Hermitian Pauli strings `γ_k` (`k : Fin (L + 2)`) for the
alternating `XX`/`ZZ` chain. -/
noncomputable def chainMajorana (L : ℕ) (k : Fin (L + 2)) : QubitOp (Fin (L + 2)) :=
  let sgn : ℂ := if (k.val / 2) % 2 = 0 then 1 else -1
  let tailOp : SingleQubitOp := if k.val % 2 = 0 then pauliZ else pauliX
  let prefixProd : QubitOp (Fin (L + 2)) :=
    ((List.finRange (L + 2)).filter (fun j ↦ j.val < k.val)).map
      (fun j ↦ embedSingle j pauliY) |>.prod
  sgn • (prefixProd * embedSingle k tailOp)

theorem chainMajorana_zero (L : ℕ) :
    chainMajorana L 0 = embedSingle (0 : Fin (L + 2)) pauliZ := by
  have hnil : ((List.finRange (L + 2)).filter (fun j : Fin (L + 2) ↦ j.val < (0 : Fin (L + 2)).val))
      = [] := by
    simp
  unfold chainMajorana
  rw [hnil]
  simp

private theorem chainMajorana_isSelfAdjoint (L : ℕ) (k : Fin (L + 2)) :
    IsSelfAdjoint (chainMajorana L k) := by
  simp only [chainMajorana, IsSelfAdjoint, star_smul, star_mul]
  have hsgn : star (if (k.val / 2) % 2 = 0 then (1 : ℂ) else -1) =
      if (k.val / 2) % 2 = 0 then (1 : ℂ) else -1 := by split_ifs <;> simp
  have htail : star (embedSingle k (if k.val % 2 = 0 then pauliZ else pauliX)) =
      embedSingle k (if k.val % 2 = 0 then pauliZ else pauliX) := by
    rw [← map_star]
    split_ifs
    · rw [pauliZ_isSelfAdjoint.star_eq]
    · rw [pauliX_isSelfAdjoint.star_eq]
  -- All factors in `prefixProd` and `embedSingle k tailOp` pairwise commute and are self-adjoint.
  let fl := (List.finRange (L + 2)).filter (fun j : Fin (L + 2) ↦ j.val < k.val)
  have hfl_nodup : fl.Nodup := (List.nodup_finRange (L + 2)).filter _
  have hpref_sa : star (fl.map fun j ↦ embedSingle j pauliY).prod =
      (fl.map fun j ↦ embedSingle j pauliY).prod := by
    have hgen : ∀ (l : List (Fin (L + 2))), l.Nodup →
        star (l.map fun j ↦ embedSingle j pauliY).prod =
          (l.map fun j ↦ embedSingle j pauliY).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have hnd := List.nodup_cons.mp hl
        simp only [List.map_cons, List.prod_cons, star_mul, ih hnd.2, ← map_star,
          pauliY_isSelfAdjoint.star_eq]
        have hcomm : Commute (embedSingle a pauliY) (as.map fun j ↦ embedSingle j pauliY).prod :=
          Commute.list_prod_right _ _ fun x hx ↦ by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            exact embedSingle_commute (fun h ↦ hnd.1 (by rwa [h])) _ _
        exact hcomm.symm.eq
    exact hgen fl hfl_nodup
  have hcomm_tail : Commute (fl.map fun j ↦ embedSingle j pauliY).prod
      (embedSingle k (if k.val % 2 = 0 then pauliZ else pauliX)) :=
    Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hjk : j.val < k.val := by simpa [fl] using hj
      exact embedSingle_commute (fun h ↦ by omega) _ _
  rw [hsgn, htail, hpref_sa, hcomm_tail.symm.eq]

private theorem list_prod_commute_of_forall {B : Type*} [Monoid B] {α : Type*}
    (l : List α) (f : α → B) (x : B) (h : ∀ a ∈ l, Commute (f a) x) :
    Commute (l.map f).prod x :=
  Commute.list_prod_left _ _ fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact h a ha

private theorem noncommProd_commute_left {α B : Type*} [Monoid B]
    (s : Finset α) (f : α → B) (hcomm : (s : Set α).Pairwise (Function.onFun Commute f))
    (y : B) (h : ∀ i ∈ s, Commute (f i) y) :
    Commute (s.noncommProd f hcomm) y :=
  (Finset.noncommProd_commute s f hcomm y fun i hi ↦ (h i hi).symm).symm

private theorem noncommProd_commute_right {α B : Type*} [Monoid B]
    (s : Finset α) (f : α → B) (hcomm : (s : Set α).Pairwise (Function.onFun Commute f))
    (y : B) (h : ∀ i ∈ s, Commute y (f i)) :
    Commute y (s.noncommProd f hcomm) :=
  Finset.noncommProd_commute s f hcomm y h

private theorem prod_embedSingle_pauliY_eq_finset (L : ℕ) (k : Fin (L + 2)) :
    let fl := (List.finRange (L + 2)).filter (fun j : Fin (L + 2) ↦ j.val < k.val)
    (fl.map fun j ↦ embedSingle j pauliY).prod =
      (Finset.univ.filter fun j : Fin (L + 2) ↦ j.val < k.val).noncommProd
        (fun j ↦ embedSingle j pauliY)
        (fun _ _ _ _ hab ↦ embedSingle_commute hab _ _) := by
  intro fl
  have hnd : fl.Nodup := (List.nodup_finRange (L + 2)).filter _
  have hto : fl.toFinset = Finset.univ.filter fun j : Fin (L + 2) ↦ j.val < k.val := by
    ext j; simp [fl]
  have hcomm : (fl.toFinset : Set (Fin (L + 2))).Pairwise
      (Function.onFun Commute fun j ↦ embedSingle j pauliY) :=
    fun _ _ _ _ hab ↦ embedSingle_commute hab _ _
  rw [(Finset.noncommProd_toFinset fl (fun j ↦ embedSingle j pauliY) hcomm hnd).symm]
  exact Finset.noncommProd_congr hto (fun _ _ ↦ rfl) _

private theorem chainMajorana_mul_self (L : ℕ) (k : Fin (L + 2)) :
    chainMajorana L k * chainMajorana L k = 1 := by
  simp only [chainMajorana, smul_mul_smul_comm]
  have hsgn2 : (if (k.val / 2) % 2 = 0 then (1 : ℂ) else -1) *
      (if (k.val / 2) % 2 = 0 then (1 : ℂ) else -1) = 1 := by split_ifs <;> norm_num
  rw [hsgn2, one_smul]
  let fl := (List.finRange (L + 2)).filter (fun j : Fin (L + 2) ↦ j.val < k.val)
  let tail := embedSingle k (if k.val % 2 = 0 then pauliZ else pauliX)
  have hcomm : Commute (fl.map fun j ↦ embedSingle j pauliY).prod tail :=
    list_prod_commute_of_forall fl _ tail fun j hj ↦ by
      have hjk : j.val < k.val := by simpa [fl] using hj
      exact embedSingle_commute (fun h ↦ by omega) _ _
  have htail2 : tail * tail = 1 := by
    simp only [tail, ← map_mul]
    split_ifs
    · rw [pauliZ_mul_self, map_one]
    · rw [pauliX_mul_self, map_one]
  have hpref2 : (fl.map fun j ↦ embedSingle j pauliY).prod *
      (fl.map fun j ↦ embedSingle j pauliY).prod = 1 := by
    have hgen : ∀ (l : List (Fin (L + 2))), l.Nodup →
        (l.map fun j ↦ embedSingle j pauliY).prod *
          (l.map fun j ↦ embedSingle j pauliY).prod = 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have hnd := List.nodup_cons.mp hl
        simp only [List.map_cons, List.prod_cons]
        have hc : Commute (embedSingle a pauliY) (as.map fun j ↦ embedSingle j pauliY).prod :=
          (list_prod_commute_of_forall as (fun j ↦ embedSingle j pauliY) (embedSingle a pauliY)
            fun b hb ↦ embedSingle_commute (fun h ↦ hnd.1 (by rwa [← h])) _ _).symm
        have ha2 : embedSingle a pauliY * embedSingle a pauliY = 1 := by
          rw [← map_mul, pauliY_mul_self, map_one]
        calc
          embedSingle a pauliY * (as.map fun j ↦ embedSingle j pauliY).prod *
              (embedSingle a pauliY * (as.map fun j ↦ embedSingle j pauliY).prod)
            = (embedSingle a pauliY * embedSingle a pauliY) *
                ((as.map fun j ↦ embedSingle j pauliY).prod *
                  (as.map fun j ↦ embedSingle j pauliY).prod) := by
              rw [mul_assoc, ← mul_assoc (as.map _).prod, ← hc.eq, mul_assoc, mul_assoc]
          _ = 1 := by rw [ha2, ih hnd.2, mul_one]
    exact hgen fl ((List.nodup_finRange (L + 2)).filter _)
  calc
    (fl.map fun j ↦ embedSingle j pauliY).prod * tail *
        ((fl.map fun j ↦ embedSingle j pauliY).prod * tail)
      = ((fl.map fun j ↦ embedSingle j pauliY).prod *
          (fl.map fun j ↦ embedSingle j pauliY).prod) * (tail * tail) := by
        rw [mul_assoc, ← mul_assoc tail, ← hcomm.eq, mul_assoc, mul_assoc]
    _ = 1 := by rw [hpref2, htail2, mul_one]

private theorem chainMajorana_anticommute (L : ℕ) {j k : Fin (L + 2)} (hjk : j ≠ k) :
    chainMajorana L j * chainMajorana L k = -(chainMajorana L k * chainMajorana L j) := by
  suffices ∀ {a b : Fin (L + 2)}, a.val < b.val →
      chainMajorana L a * chainMajorana L b = -(chainMajorana L b * chainMajorana L a) by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · exact this hlt
    · rw [this hgt, neg_neg]
  intro a b hab
  simp only [chainMajorana, smul_mul_smul_comm, ← smul_neg]
  rw [mul_comm (if (b.val / 2) % 2 = 0 then (1 : ℂ) else -1)]
  congr 1
  -- Split `b`'s prefix at `a` using `Finset.noncommProd`!
  let sa : Finset (Fin (L + 2)) := Finset.univ.filter fun i ↦ i.val < a.val
  let sb : Finset (Fin (L + 2)) := Finset.univ.filter fun i ↦ i.val < b.val
  have ha_mem : a ∈ sb := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
  let sb' : Finset (Fin (L + 2)) := sb.erase a
  let Pa : QubitOp (Fin (L + 2)) := sa.noncommProd (fun i ↦ embedSingle i pauliY)
    (fun x _ y _ hxy ↦ embedSingle_commute hxy _ _)
  let Pb' : QubitOp (Fin (L + 2)) := sb'.noncommProd (fun i ↦ embedSingle i pauliY)
    (fun x _ y _ hxy ↦ embedSingle_commute hxy _ _)
  let Ta : QubitOp (Fin (L + 2)) := embedSingle a (if a.val % 2 = 0 then pauliZ else pauliX)
  let Tb : QubitOp (Fin (L + 2)) := embedSingle b (if b.val % 2 = 0 then pauliZ else pauliX)
  let Ya : QubitOp (Fin (L + 2)) := embedSingle a pauliY
  rw [prod_embedSingle_pauliY_eq_finset L a, prod_embedSingle_pauliY_eq_finset L b]
  have hPb_split : sb.noncommProd (fun i ↦ embedSingle i pauliY)
      (fun x _ y _ hxy ↦ embedSingle_commute hxy _ _) = Ya * Pb' := by
    have hins : insert a sb' = sb := Finset.insert_erase ha_mem
    have hnot : a ∉ sb' := Finset.notMem_erase a sb
    calc
      sb.noncommProd (fun i ↦ embedSingle i pauliY)
          (fun x _ y _ hxy ↦ embedSingle_commute hxy _ _)
        = (insert a sb').noncommProd (fun i ↦ embedSingle i pauliY)
            (fun x _ y _ hxy ↦ embedSingle_commute hxy _ _) :=
          Finset.noncommProd_congr hins.symm (fun _ _ ↦ rfl) _
      _ = Ya * Pb' := Finset.noncommProd_insert_of_notMem sb' a _ _ hnot
  rw [hPb_split]
  have hc_Pa_Ya : Commute Pa Ya :=
    noncommProd_commute_left sa (fun i ↦ embedSingle i pauliY) _ Ya fun i hi ↦ by
      have hia : i.val < a.val := (Finset.mem_filter.mp hi).2
      exact embedSingle_commute (by intro h; subst h; omega) _ _
  have hc_Pa_Pb' : Commute Pa Pb' :=
    noncommProd_commute_left sa (fun i ↦ embedSingle i pauliY) _ Pb' fun i _ ↦
      noncommProd_commute_right sb' (fun j ↦ embedSingle j pauliY) _ (embedSingle i pauliY)
        fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; exact Commute.refl _
          · exact embedSingle_commute hij _ _
  have hc_Pa_Tb : Commute Pa Tb :=
    noncommProd_commute_left sa (fun i ↦ embedSingle i pauliY) _ Tb fun i hi ↦ by
      have hia : i.val < a.val := (Finset.mem_filter.mp hi).2
      exact embedSingle_commute (by intro h; subst h; omega) _ _
  have hc_Ta_Pb' : Commute Ta Pb' :=
    noncommProd_commute_right sb' (fun i ↦ embedSingle i pauliY) _ Ta fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      exact embedSingle_commute hia.symm _ _
  have hc_Ta_Tb : Commute Ta Tb :=
    embedSingle_commute (by intro h; subst h; omega) _ _
  have hc_Ya_Pb' : Commute Ya Pb' :=
    noncommProd_commute_right sb' (fun i ↦ embedSingle i pauliY) _ Ya fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      exact embedSingle_commute hia.symm _ _
  have hc_Ya_Tb : Commute Ya Tb :=
    embedSingle_commute (by intro h; subst h; omega) _ _
  have hc_Pb'_Tb : Commute Pb' Tb :=
    noncommProd_commute_left sb' (fun i ↦ embedSingle i pauliY) _ Tb fun i hi ↦ by
      have hib : i.val < b.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      exact embedSingle_commute (by intro h; subst h; omega) _ _
  have hanti : Ta * Ya = -(Ya * Ta) := by
    simp only [Ta, Ya, ← map_mul, ← map_neg]
    congr 1
    split_ifs
    · rw [pauliZ_mul_pauliY, pauliY_mul_pauliZ, neg_smul]
    · rw [pauliX_mul_pauliY, pauliY_mul_pauliX, neg_smul, neg_neg]
  calc
    Pa * Ta * (Ya * Pb' * Tb)
      = Pa * (Ta * Ya) * Pb' * Tb := by noncomm_ring
    _ = Pa * (-(Ya * Ta)) * Pb' * Tb := by rw [hanti]
    _ = -((Pa * Ya) * (Ta * Pb') * Tb) := by noncomm_ring
    _ = -((Ya * Pa) * (Pb' * Ta) * Tb) := by rw [hc_Pa_Ya.eq, hc_Ta_Pb'.eq]
    _ = -(Ya * (Pa * Pb') * (Ta * Tb)) := by noncomm_ring
    _ = -(Ya * (Pb' * Pa) * (Tb * Ta)) := by rw [hc_Pa_Pb'.eq, hc_Ta_Tb.eq]
    _ = -(Ya * Pb' * (Pa * Tb) * Ta) := by noncomm_ring
    _ = -(Ya * Pb' * (Tb * Pa) * Ta) := by rw [hc_Pa_Tb.eq]
    _ = -(Ya * Pb' * Tb * (Pa * Ta)) := by noncomm_ring

/-- For any real linear combination of `chainMajorana`, its operator norm is the Euclidean norm
of its coefficients (hence at least `|c k|` for every `k`). -/
theorem abs_coeff_le_norm_sum_chainMajorana (L : ℕ) (c : Fin (L + 2) → ℝ)
    (k : Fin (L + 2)) :
    |c k| ≤ ‖∑ j : Fin (L + 2), (c j : ℂ) • chainMajorana L j‖ := by
  let S : QubitOp (Fin (L + 2)) := ∑ j : Fin (L + 2), (c j : ℂ) • chainMajorana L j
  have hS_sa : IsSelfAdjoint S := by
    simp only [S, IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [star_smul, (chainMajorana_isSelfAdjoint L j).star_eq]
  have hS_sq : S * S = ((∑ j : Fin (L + 2), c j ^ 2 : ℝ) : ℂ) • (1 : QubitOp (Fin (L + 2))) := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    have hdiag : ∑ i : Fin (L + 2), ∑ j : Fin (L + 2),
        ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j) =
        ∑ i : Fin (L + 2), ((c i : ℂ) * (c i : ℂ)) • (1 : QubitOp (Fin (L + 2))) := by
      have hsplit (i : Fin (L + 2)) :
          ∑ j : Fin (L + 2), ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j) =
            ((c i : ℂ) * (c i : ℂ)) • (1 : QubitOp (Fin (L + 2))) +
            ∑ j ∈ Finset.univ.erase i,
              ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), chainMajorana_mul_self]
      simp_rw [hsplit, Finset.sum_add_distrib]
      suffices hzero : ∑ i : Fin (L + 2), ∑ j ∈ Finset.univ.erase i,
          ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j) = 0 by
        rw [hzero, add_zero]
      have hneg : ∑ i : Fin (L + 2), ∑ j ∈ Finset.univ.erase i,
          ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j) =
          -(∑ i : Fin (L + 2), ∑ j ∈ Finset.univ.erase i,
            ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j)) := by
        -- Swap `i` and `j` via `Finset.sum_comm` on indicator.
        have hrew : ∀ (f : Fin (L + 2) → Fin (L + 2) → QubitOp (Fin (L + 2))),
            ∑ i : Fin (L + 2), ∑ j ∈ Finset.univ.erase i, f i j =
              ∑ i : Fin (L + 2), ∑ j : Fin (L + 2), if i ≠ j then f i j else 0 := by
          intro f
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp [ne_comm]
        rw [hrew]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i ≠ j
        · rw [ite_eq_left hij.symm, ite_eq_left hij, chainMajorana_anticommute L hij.symm,
            smul_neg, mul_comm (c j : ℂ) (c i : ℂ)]
        · rw [ite_eq_right (fun h ↦ hij h.symm), ite_eq_right hij, neg_zero]
      have h2 : (2 : ℂ) • (∑ i : Fin (L + 2), ∑ j ∈ Finset.univ.erase i,
          ((c i : ℂ) * (c j : ℂ)) • (chainMajorana L i * chainMajorana L j)) = 0 := by
        rw [two_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [Finset.sum_comm, hdiag, ← Finset.sum_smul]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_sq : ‖S‖ ^ 2 = ∑ j : Fin (L + 2), c j ^ 2 := by
    have h1 := hS_sa.norm_mul_self
    rw [hS_sq, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1.symm
  have hle : c k ^ 2 ≤ ‖S‖ ^ 2 := by
    rw [hnorm_sq]
    exact Finset.single_le_sum (f := fun j ↦ c j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [← sq_abs] at hle
  nlinarith [abs_nonneg (c k), norm_nonneg S]

/-- Commutator action of a single bond `h_j` of the alternating `XX`/`ZZ` chain on `γ_k`:
`i [h_j, γ_k] = 2 γ_{k+1}` if `j = k`, `-2 γ_{k-1}` if `j + 1 = k`, and `0` otherwise. -/
theorem i_smul_comm_chainBond_chainMajorana (L : ℕ) {j : ℕ} (hj : j ≤ L)
    (k : Fin (L + 2)) :
    let u : Fin (L + 2) := ⟨j, by omega⟩
    let v : Fin (L + 2) := ⟨j + 1, by omega⟩
    let hjOp : QubitOp (Fin (L + 2)) :=
      embedOp (s(u, v) : Sym2 (Fin (L + 2))).toFinset (chainEdgeOp L s(u, v))
    Complex.I • opComm hjOp (chainMajorana L k) =
      (if h1 : j = k.val then (2 : ℂ) • chainMajorana L ⟨j + 1, by omega⟩ else 0) +
      (if h2 : j + 1 = k.val then (-2 : ℂ) • chainMajorana L ⟨j, by omega⟩ else 0) := by
  intro u v hjOp
  have hbond : hjOp = embedSingle u (if j % 2 = 0 then pauliX else pauliZ) *
      embedSingle v (if j % 2 = 0 then pauliX else pauliZ) := embedOp_chainEdgeOp_eq L hj
  let Pj : SingleQubitOp := if j % 2 = 0 then pauliX else pauliZ
  let sk : Finset (Fin (L + 2)) := Finset.univ.filter fun i ↦ i.val < k.val
  let Pk : QubitOp (Fin (L + 2)) := sk.noncommProd (fun i ↦ embedSingle i pauliY)
    (fun a _ b _ hab ↦ embedSingle_commute hab _ _)
  let Tk : QubitOp (Fin (L + 2)) := embedSingle k (if k.val % 2 = 0 then pauliZ else pauliX)
  let sgnk : ℂ := if (k.val / 2) % 2 = 0 then 1 else -1
  have hγk : chainMajorana L k = sgnk • (Pk * Tk) := by
    simp only [chainMajorana, sgnk, Pk, Tk, sk]
    rw [prod_embedSingle_pauliY_eq_finset L k]
  rw [hbond, hγk, opComm_smul_right]
  by_cases hjk1 : j = k.val
  · -- Case `j = k`: `h_k` acts on `{k, k+1}`, `γ_k` acts on `{0..k}`.
    have hjk2 : ¬(j + 1 = k.val) := by omega
    rw [dite_eq_left hjk1, dite_eq_right hjk2, add_zero]
    have huk : u = k := Fin.ext hjk1
    have hcu : Commute (embedSingle u Pj) Pk :=
      noncommProd_commute_right sk (fun i ↦ embedSingle i pauliY) _ (embedSingle u Pj)
        fun i hi ↦ by
          have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
          exact embedSingle_commute (by
            intro h; have : u.val = i.val := congrArg Fin.val h; simp [u] at this; omega) _ _
    have hcv : Commute (embedSingle v Pj) Pk :=
      noncommProd_commute_right sk (fun i ↦ embedSingle i pauliY) _ (embedSingle v Pj)
        fun i hi ↦ by
          have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
          exact embedSingle_commute (by
            intro h; have : v.val = i.val := congrArg Fin.val h; simp [v] at this; omega) _ _
    have hcvT : Commute (embedSingle v Pj) Tk :=
      embedSingle_commute (by
        intro h
        have hv : v.val = k.val := congrArg Fin.val h
        simp [v] at hv; omega) _ _
    have hcomm_calc : opComm (embedSingle u Pj * embedSingle v Pj) (Pk * Tk) =
        Pk * opComm (embedSingle u Pj) Tk * embedSingle v Pj := by
      simp only [opComm]
      calc
        embedSingle u Pj * embedSingle v Pj * (Pk * Tk) -
            Pk * Tk * (embedSingle u Pj * embedSingle v Pj)
          = embedSingle u Pj * (embedSingle v Pj * Pk) * Tk -
            Pk * (Tk * embedSingle u Pj) * embedSingle v Pj := by noncomm_ring
        _ = (embedSingle u Pj * Pk) * (embedSingle v Pj * Tk) -
            Pk * (Tk * embedSingle u Pj) * embedSingle v Pj := by rw [hcv.eq]; noncomm_ring
        _ = (Pk * embedSingle u Pj) * (Tk * embedSingle v Pj) -
            Pk * (Tk * embedSingle u Pj) * embedSingle v Pj := by rw [hcu.eq, hcvT.eq]
        _ = Pk * (embedSingle u Pj * Tk - Tk * embedSingle u Pj) * embedSingle v Pj := by
          noncomm_ring
    rw [hcomm_calc]
    -- Compute `I • [Pj, tail_k]` at site `u = k` and relate to `γ_{k+1}`!
    have hsk_next : (Finset.univ.filter fun i : Fin (L + 2) ↦ i.val < j + 1) = insert u sk := by
      ext i; simp only [sk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, u]; omega
    have hu_not : u ∉ sk := by simp [sk, u, hjk1]
    have hγ_next : chainMajorana L ⟨j + 1, by omega⟩ =
        (if ((j + 1) / 2) % 2 = 0 then (1 : ℂ) else -1) •
          (Pk * embedSingle u pauliY * embedSingle v Pj) := by
      simp only [chainMajorana]
      rw [prod_embedSingle_pauliY_eq_finset L ⟨j + 1, by omega⟩]
      have hnp : (Finset.univ.filter fun i : Fin (L + 2) ↦ i.val < j + 1).noncommProd
          (fun i ↦ embedSingle i pauliY) (fun a _ b _ hab ↦ embedSingle_commute hab _ _) =
          Pk * embedSingle u pauliY := by
        calc
          (Finset.univ.filter fun i : Fin (L + 2) ↦ i.val < j + 1).noncommProd
              (fun i ↦ embedSingle i pauliY) (fun a _ b _ hab ↦ embedSingle_commute hab _ _)
            = (insert u sk).noncommProd (fun i ↦ embedSingle i pauliY)
                (fun a _ b _ hab ↦ embedSingle_commute hab _ _) :=
              Finset.noncommProd_congr hsk_next (fun _ _ ↦ rfl) _
          _ = embedSingle u pauliY * Pk :=
              Finset.noncommProd_insert_of_notMem sk u _ _ hu_not
          _ = Pk * embedSingle u pauliY :=
              (noncommProd_commute_right sk (fun i ↦ embedSingle i pauliY) _ (embedSingle u pauliY)
                fun i hi ↦ by
                  have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
                  exact embedSingle_commute (by
                    intro h; have : u.val = i.val := congrArg Fin.val h
                    simp [u] at this; omega) _ _).eq
      have htail_next : (if (j + 1) % 2 = 0 then pauliZ else pauliX) = Pj := by
        simp only [Pj]
        by_cases hp : j % 2 = 0
        · have h1 : ¬((j + 1) % 2 = 0) := by omega
          simp [hp, h1]
        · have h1 : (j + 1) % 2 = 0 := by omega
          simp [hp, h1]
      rw [hnp, htail_next]
    rw [hγ_next]
    -- Evaluate single-site commutator `opComm (embedSingle u Pj) Tk` for even vs odd `j`.
    have hsite : opComm (embedSingle u Pj) Tk =
        (if j % 2 = 0 then (-2 * Complex.I) else (2 * Complex.I)) • embedSingle u pauliY := by
      simp only [Tk, ← huk, Pj, opComm, ← map_mul, ← map_sub, ← map_smul]
      congr 1
      have hu_val : u.val = j := rfl
      rw [hu_val]
      by_cases hp : j % 2 = 0
      · simp only [hp, ↓reduceIte, pauliX_mul_pauliZ, pauliZ_mul_pauliX]
        rw [← sub_smul]; congr 1; ring
      · simp only [hp, ↓reduceIte, pauliZ_mul_pauliX, pauliX_mul_pauliZ]
        rw [← sub_smul]; congr 1; ring
    rw [hsite, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
    congr 1
    have hpar : Complex.I * sgnk * (if j % 2 = 0 then (-2 * Complex.I) else (2 * Complex.I)) =
        2 * (if ((j + 1) / 2) % 2 = 0 then (1 : ℂ) else -1) := by
      simp only [sgnk, ← hjk1]
      have hmod4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hmod4 with h4 | h4 | h4 | h4
      · have h1 : (j / 2) % 2 = 0 := by omega
        have h2 : j % 2 = 0 := by omega
        have h3 : ((j + 1) / 2) % 2 = 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
      · have h1 : (j / 2) % 2 = 0 := by omega
        have h2 : ¬(j % 2 = 0) := by omega
        have h3 : ¬(((j + 1) / 2) % 2 = 0) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
      · have h1 : ¬((j / 2) % 2 = 0) := by omega
        have h2 : j % 2 = 0 := by omega
        have h3 : ¬(((j + 1) / 2) % 2 = 0) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
      · have h1 : ¬((j / 2) % 2 = 0) := by omega
        have h2 : ¬(j % 2 = 0) := by omega
        have h3 : ((j + 1) / 2) % 2 = 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
    exact hpar
  · by_cases hjk2 : j + 1 = k.val
    · -- Case `j + 1 = k`: `h_{k-1}` acts on `{k-1, k}` and `γ_k` has `Y_{k-1} P_{k-1}` there.
      rw [dite_eq_right hjk1, dite_eq_left hjk2, zero_add]
      have hvk : v = k := Fin.ext hjk2
      have hTk_eq : Tk = embedSingle v Pj := by
        simp only [Tk, Pj, ← hvk]
        congr 1
        have hv_val : v.val = j + 1 := rfl
        rw [hv_val]
        by_cases hp : j % 2 = 0
        · have h1 : ¬((j + 1) % 2 = 0) := by omega
          simp [hp, h1]
        · have h1 : (j + 1) % 2 = 0 := by omega
          simp [hp, h1]
      let sk_prev : Finset (Fin (L + 2)) := Finset.univ.filter fun i ↦ i.val < j
      have hsk_eq : sk = insert u sk_prev := by
        ext i; simp only [sk, sk_prev, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff, u]; omega
      have hu_not : u ∉ sk_prev := by simp [sk_prev, u]
      let Pprev : QubitOp (Fin (L + 2)) := sk_prev.noncommProd (fun i ↦ embedSingle i pauliY)
        (fun a _ b _ hab ↦ embedSingle_commute hab _ _)
      have hPk_split : Pk = Pprev * embedSingle u pauliY := by
        calc
          Pk = (insert u sk_prev).noncommProd (fun i ↦ embedSingle i pauliY)
                (fun a _ b _ hab ↦ embedSingle_commute hab _ _) :=
            Finset.noncommProd_congr hsk_eq (fun _ _ ↦ rfl) _
          _ = embedSingle u pauliY * Pprev :=
            Finset.noncommProd_insert_of_notMem sk_prev u _ _ hu_not
          _ = Pprev * embedSingle u pauliY :=
            (noncommProd_commute_right sk_prev (fun i ↦ embedSingle i pauliY) _
              (embedSingle u pauliY) fun i hi ↦ by
                have hij : i.val < j := (Finset.mem_filter.mp hi).2
                exact embedSingle_commute (by
                  intro h; have : u.val = i.val := congrArg Fin.val h
                  simp [u] at this; omega) _ _).eq
      have hcu : Commute (embedSingle u Pj) Pprev :=
        noncommProd_commute_right sk_prev (fun i ↦ embedSingle i pauliY) _ (embedSingle u Pj)
          fun i hi ↦ by
            have hij : i.val < j := (Finset.mem_filter.mp hi).2
            exact embedSingle_commute (by
              intro h; have : u.val = i.val := congrArg Fin.val h
              simp [u] at this; omega) _ _
      have hcv : Commute (embedSingle v Pj) Pprev :=
        noncommProd_commute_right sk_prev (fun i ↦ embedSingle i pauliY) _ (embedSingle v Pj)
          fun i hi ↦ by
            have hij : i.val < j := (Finset.mem_filter.mp hi).2
            exact embedSingle_commute (by
              intro h; have : v.val = i.val := congrArg Fin.val h
              simp [v] at this; omega) _ _
      have hcuv : Commute (embedSingle v Pj) (embedSingle u pauliY) :=
        embedSingle_commute (by intro h; simp [u, v, Fin.ext_iff] at h) _ _
      have hv2 : embedSingle v Pj * embedSingle v Pj = 1 := by
        rw [← map_mul]; simp only [Pj]
        split_ifs <;> [rw [pauliX_mul_self]; rw [pauliZ_mul_self]] <;> exact map_one _
      have hcomm_calc : opComm (embedSingle u Pj * embedSingle v Pj) (Pk * Tk) =
          Pprev * opComm (embedSingle u Pj) (embedSingle u pauliY) := by
        rw [hPk_split, hTk_eq]
        simp only [opComm]
        calc
          embedSingle u Pj * embedSingle v Pj * (Pprev * embedSingle u pauliY * embedSingle v Pj) -
              Pprev * embedSingle u pauliY * embedSingle v Pj *
                (embedSingle u Pj * embedSingle v Pj)
            = embedSingle u Pj * (embedSingle v Pj * Pprev) * embedSingle u pauliY *
                embedSingle v Pj -
              Pprev * embedSingle u pauliY * (embedSingle v Pj * embedSingle u Pj) *
                embedSingle v Pj := by
                noncomm_ring
          _ = (embedSingle u Pj * Pprev) * (embedSingle v Pj * embedSingle u pauliY) *
                embedSingle v Pj -
              Pprev * embedSingle u pauliY * (embedSingle u Pj * embedSingle v Pj) *
                embedSingle v Pj := by
                have hcuv' : Commute (embedSingle v Pj) (embedSingle u Pj) :=
                  embedSingle_commute (by intro h; simp [u, v, Fin.ext_iff] at h) _ _
                rw [hcv.eq, hcuv'.eq]; noncomm_ring
          _ = Pprev * embedSingle u Pj * embedSingle u pauliY *
                (embedSingle v Pj * embedSingle v Pj) -
              Pprev * embedSingle u pauliY * embedSingle u Pj *
                (embedSingle v Pj * embedSingle v Pj) := by
                rw [hcu.eq, hcuv.eq]; noncomm_ring
          _ = Pprev * (embedSingle u Pj * embedSingle u pauliY -
                embedSingle u pauliY * embedSingle u Pj) := by
                rw [hv2]; noncomm_ring
      rw [hcomm_calc]
      have hγ_prev : chainMajorana L ⟨j, by omega⟩ =
          (if (j / 2) % 2 = 0 then (1 : ℂ) else -1) •
            (Pprev * embedSingle u (if j % 2 = 0 then pauliZ else pauliX)) := by
        simp only [chainMajorana]
        rw [prod_embedSingle_pauliY_eq_finset L ⟨j, by omega⟩]
      rw [hγ_prev]
      have hsite : opComm (embedSingle u Pj) (embedSingle u pauliY) =
          (if j % 2 = 0 then (2 * Complex.I) else (-2 * Complex.I)) •
            embedSingle u (if j % 2 = 0 then pauliZ else pauliX) := by
        simp only [Pj, opComm, ← map_mul, ← map_sub, ← map_smul]
        congr 1
        by_cases hp : j % 2 = 0
        · simp only [hp, ↓reduceIte, pauliX_mul_pauliY, pauliY_mul_pauliX]
          rw [← sub_smul]; congr 1; ring
        · simp only [hp, ↓reduceIte, pauliZ_mul_pauliY, pauliY_mul_pauliZ]
          rw [← sub_smul]; congr 1; ring
      rw [hsite, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1
      have hpar : Complex.I * sgnk * (if j % 2 = 0 then (2 * Complex.I) else (-2 * Complex.I)) =
          (-2) * (if (j / 2) % 2 = 0 then (1 : ℂ) else -1) := by
        simp only [sgnk, ← hjk2]
        have hmod4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hmod4 with h4 | h4 | h4 | h4
        · have h1 : ((j + 1) / 2) % 2 = 0 := by omega
          have h2 : j % 2 = 0 := by omega
          have h3 : (j / 2) % 2 = 0 := by omega
          simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
        · have h1 : ¬(((j + 1) / 2) % 2 = 0) := by omega
          have h2 : ¬(j % 2 = 0) := by omega
          have h3 : (j / 2) % 2 = 0 := by omega
          simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
        · have h1 : ¬(((j + 1) / 2) % 2 = 0) := by omega
          have h2 : j % 2 = 0 := by omega
          have h3 : ¬((j / 2) % 2 = 0) := by omega
          simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
        · have h1 : ((j + 1) / 2) % 2 = 0 := by omega
          have h2 : ¬(j % 2 = 0) := by omega
          have h3 : ¬((j / 2) % 2 = 0) := by omega
          simp only [h1, h2, h3, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
      exact hpar
    · -- Case `j ≠ k` and `j + 1 ≠ k`: either `j > k` or `j + 1 < k`.
      rw [dite_eq_right hjk1, dite_eq_right hjk2, add_zero]
      suffices h0 : opComm (embedSingle u Pj * embedSingle v Pj) (Pk * Tk) = 0 by
        rw [h0, smul_zero, smul_zero]
      by_cases hgt : k.val < j
      · refine opComm_eq_zero_of_commute (Commute.mul_left ?_ ?_)
        · refine Commute.mul_right ?_ ?_
          · exact noncommProd_commute_right sk (fun i ↦ embedSingle i pauliY) _
              (embedSingle u Pj) fun i hi ↦ by
                have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
                exact embedSingle_commute (by
                  intro h; have : u.val = i.val := congrArg Fin.val h
                  simp [u] at this; omega) _ _
          · exact embedSingle_commute (by
              intro h
              have hu : u.val = k.val := congrArg Fin.val h
              simp [u] at hu; omega) _ _
        · refine Commute.mul_right ?_ ?_
          · exact noncommProd_commute_right sk (fun i ↦ embedSingle i pauliY) _
              (embedSingle v Pj) fun i hi ↦ by
                have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
                exact embedSingle_commute (by
                  intro h; have : v.val = i.val := congrArg Fin.val h
                  simp [v] at this; omega) _ _
          · exact embedSingle_commute (by
              intro h
              have hv : v.val = k.val := congrArg Fin.val h
              simp [v] at hv; omega) _ _
      · -- `j + 1 < k`: both `u` and `v` lie in `sk`, so `Pj_u Pj_v` commutes with `Y_u Y_v`.
        have hlt : j + 1 < k.val := by omega
        have hu_mem : u ∈ sk := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [u]; omega⟩
        have hv_mem : v ∈ sk := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [v]; omega⟩
        have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
        let sk'' : Finset (Fin (L + 2)) := (sk.erase u).erase v
        let P'' : QubitOp (Fin (L + 2)) := sk''.noncommProd (fun i ↦ embedSingle i pauliY)
          (fun a _ b _ hab ↦ embedSingle_commute hab _ _)
        have hPk_split : Pk = embedSingle u pauliY * embedSingle v pauliY * P'' := by
          have hv_in : v ∈ sk.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_mem⟩
          have h1 : insert u (sk.erase u) = sk := Finset.insert_erase hu_mem
          have h2 : insert v sk'' = sk.erase u := Finset.insert_erase hv_in
          calc
            Pk = (insert u (sk.erase u)).noncommProd (fun i ↦ embedSingle i pauliY)
                  (fun a _ b _ hab ↦ embedSingle_commute hab _ _) :=
              Finset.noncommProd_congr h1.symm (fun _ _ ↦ rfl) _
            _ = embedSingle u pauliY * (sk.erase u).noncommProd (fun i ↦ embedSingle i pauliY)
                  (fun a _ b _ hab ↦ embedSingle_commute hab _ _) :=
              Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase u sk)
            _ = embedSingle u pauliY * (insert v sk'').noncommProd (fun i ↦ embedSingle i pauliY)
                  (fun a _ b _ hab ↦ embedSingle_commute hab _ _) := by
              congr 1; exact Finset.noncommProd_congr h2.symm (fun _ _ ↦ rfl) _
            _ = embedSingle u pauliY * (embedSingle v pauliY * P'') := by
              congr 1
              exact Finset.noncommProd_insert_of_notMem sk'' v _ _ (Finset.notMem_erase v _)
            _ = embedSingle u pauliY * embedSingle v pauliY * P'' := by rw [mul_assoc]
        have hanti_uv (w : Fin (L + 2)) :
            embedSingle w Pj * embedSingle w pauliY =
              -(embedSingle w pauliY * embedSingle w Pj) := by
          simp only [Pj, ← map_mul, ← map_neg]
          congr 1
          split_ifs
          · rw [pauliX_mul_pauliY, pauliY_mul_pauliX, neg_smul, neg_neg]
          · rw [pauliZ_mul_pauliY, pauliY_mul_pauliZ, neg_smul]
        have hc_uv : Commute (embedSingle u Pj * embedSingle v Pj)
            (embedSingle u pauliY * embedSingle v pauliY) := by
          have hc1 : Commute (embedSingle v Pj) (embedSingle u pauliY) :=
            embedSingle_commute huv.symm _ _
          have hc2 : Commute (embedSingle u Pj) (embedSingle v pauliY) :=
            embedSingle_commute huv _ _
          change embedSingle u Pj * embedSingle v Pj *
              (embedSingle u pauliY * embedSingle v pauliY) =
            embedSingle u pauliY * embedSingle v pauliY *
              (embedSingle u Pj * embedSingle v Pj)
          calc
            embedSingle u Pj * embedSingle v Pj * (embedSingle u pauliY * embedSingle v pauliY)
              = embedSingle u Pj * (embedSingle v Pj * embedSingle u pauliY) *
                  embedSingle v pauliY := by noncomm_ring
            _ = (embedSingle u Pj * embedSingle u pauliY) *
                  (embedSingle v Pj * embedSingle v pauliY) := by rw [hc1.eq]; noncomm_ring
            _ = (-(embedSingle u pauliY * embedSingle u Pj)) *
                  (-(embedSingle v pauliY * embedSingle v Pj)) := by
                rw [hanti_uv u, hanti_uv v]
            _ = embedSingle u pauliY * (embedSingle u Pj * embedSingle v pauliY) *
                  embedSingle v Pj := by noncomm_ring
            _ = embedSingle u pauliY * embedSingle v pauliY *
                  (embedSingle u Pj * embedSingle v Pj) := by rw [hc2.eq]; noncomm_ring
        have hc_P'' : Commute (embedSingle u Pj * embedSingle v Pj) P'' :=
          Commute.mul_left
            (noncommProd_commute_right sk'' (fun i ↦ embedSingle i pauliY) _
              (embedSingle u Pj) fun i hi ↦ by
                have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                exact embedSingle_commute hiu.symm _ _)
            (noncommProd_commute_right sk'' (fun i ↦ embedSingle i pauliY) _
              (embedSingle v Pj) fun i hi ↦ by
                have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
                exact embedSingle_commute hiv.symm _ _)
        have hc_Tk : Commute (embedSingle u Pj * embedSingle v Pj) Tk :=
          Commute.mul_left
            (embedSingle_commute (by
              intro h; have hu : u.val = k.val := congrArg Fin.val h; simp [u] at hu; omega) _ _)
            (embedSingle_commute (by
              intro h; have hv : v.val = k.val := congrArg Fin.val h; simp [v] at hv; omega) _ _)
        rw [hPk_split, mul_assoc]
        exact opComm_eq_zero_of_commute (hc_uv.mul_right (hc_P''.mul_right hc_Tk))


end Papers.arxiv_2301_11420
