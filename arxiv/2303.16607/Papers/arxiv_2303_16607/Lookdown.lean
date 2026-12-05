module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.Defs
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric Inclusion Process: Annihilation Operators, Lookdown Representation, and Intertwining

Formalization of the annihilation operators $\mathfrak{a}_k$, their compositions, the lookdown
representation of $\mathrm{SIP}_k(G, \alpha)$ on labeled particle configurations, the intertwining
relation $\mathfrak{a}_k L_{k-1} = L_k \mathfrak{a}_k$, and the invariant measure and
time-reversal properties from Section 2 and Appendix A of Kim and Sau (arXiv:2303.16607),
under standard Lean axioms.

## Main declarations

* `annOp`, `annIter`, `annIter_apply_eq`, `annIter_one_apply`: annihilation operators and iterated
  binomial-coefficient formulas.
* `symmOp`, `phiConfig`, `topAnnOp`, `annOp_comp_phiConfig`, `topAnnOp_injective`,
  `annOp_injective`, `annIter_injective`: symmetrization, label erasure, top-particle
  annihilation, and injectivity.
* `symLabeledRate`, `symLabeledGen`, `lookdownRate`, `lookdownGen`, `topAnnOp_lookdownGen`,
  `symmOp_lookdownGen`, `annOp_sipGen`, `annIter_sipGen`: labeled symmetric and lookdown SIP
  generators and intertwining.
* `omegaWeight`, `isProbDist_omegaWeight`, `isJumpReversible_symLabeledRate`,
  `isJumpInvariant_lookdownRate`, `lookdown_not_reversible_counterexample`, `lookdownRevRate`,
  `lookdownRevGen`, `symmOp_lookdownGen_eq_lookdownRevGen_symmOp`, `topCreOp`,
  `topCreOp_lookdownRevGen`: stationary distribution, non-reversibility counterexample, and
  time-reversal intertwining.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2303_16607

/-! ### 1. Annihilation operators and iterated formulas -/

section Annihilation

/-- The annihilation operator $\mathfrak{a}_{k+1} : \mathbb{R}^{\Xi_k} \to \mathbb{R}^{\Xi_{k+1}}$
defined by $(\mathfrak{a}_{k+1} g)(\eta) = \sum_{x \in V} \eta_x g(\eta - \delta_x)$. -/
def annOp (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (Xi V k → ℝ) →ₗ[ℝ] (Xi V (k + 1) → ℝ) where
  toFun g η := ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0
  map_add' _ _ := by
    ext η; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := by
    ext η; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Definitional expansion of `annOp`. -/
theorem annOp_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (annOp V k : (Xi V k → ℝ) → (Xi V (k + 1) → ℝ)) =
      fun g η ↦ ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0 := by rfl

/-- Evaluation formula for `annOp`. -/
@[simp, grind =]
theorem annOp_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (g : Xi V k → ℝ)
    (η : Xi V (k + 1)) :
    annOp V k g η = ∑ x : V, if hx : 1 ≤ η x then (η x : ℝ) * g (subSite η hx) else 0 := by rfl

/-- Evaluating `annOp` on a constant function `fun _ ↦ c` yields `((k : ℝ) + 1) * c`. -/
theorem annOp_const (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (c : ℝ)
    (η : Xi V (k + 1)) : annOp V k (fun _ ↦ c) η = ((k : ℝ) + 1) * c := by
  rw [annOp_apply]
  have hsum : ∑ x : V, (if _ : 1 ≤ η x then (η x : ℝ) * c else 0) = ∑ x : V, (η x : ℝ) * c :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : 1 ≤ η x <;> [simp [hx]; simp [show η x = 0 by omega]]
  rw [hsum, ← Finset.sum_mul, ← Nat.cast_sum, η.sum_coe_eq, Nat.cast_add, Nat.cast_one]

/-- Evaluating `annOp` on the constant `1` function yields `(k : ℝ) + 1`. -/
theorem annOp_one (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (η : Xi V (k + 1)) :
    annOp V k (fun _ ↦ (1 : ℝ)) η = (k : ℝ) + 1 := by rw [annOp_const, mul_one]

/-- At `k = 0`, `annOp V 0 g η` equals `g default` for any `η : Xi V 1`. -/
theorem annOp_zero_apply {V : Type*} [Fintype V] [DecidableEq V] (g : Xi V 0 → ℝ)
    (η : Xi V 1) : annOp V 0 g η = g default := by
  have hconst : g = fun _ ↦ g default := funext fun ξ ↦ congrArg g (Unique.eq_default ξ)
  conv_lhs => rw [hconst, annOp_const]
  simp

/-- Iterated annihilation operator
$\mathfrak{a}_{\ell + m} \circ \cdots \circ \mathfrak{a}_{\ell + 1} :
\mathbb{R}^{\Xi_\ell} \to \mathbb{R}^{\Xi_{\ell + m}}$. -/
def annIter (V : Type*) [Fintype V] [DecidableEq V] (ℓ : ℕ) :
    ∀ m : ℕ, (Xi V ℓ → ℝ) →ₗ[ℝ] (Xi V (ℓ + m) → ℝ)
  | 0 => LinearMap.id
  | m + 1 => (annOp V (ℓ + m)).comp (annIter V ℓ m)

/-- Definitional expansion of `annIter` at `0`. -/
theorem annIter_zero (V : Type*) [Fintype V] [DecidableEq V] (ℓ : ℕ) :
    annIter V ℓ 0 = LinearMap.id := by rfl

/-- Definitional expansion of `annIter` at `m + 1`. -/
theorem annIter_succ (V : Type*) [Fintype V] [DecidableEq V] (ℓ m : ℕ) :
    annIter V ℓ (m + 1) = (annOp V (ℓ + m)).comp (annIter V ℓ m) := by rfl

/-- Evaluation of `annIter` at `0`. -/
@[simp, grind =]
theorem annIter_zero_apply {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ) (g : Xi V ℓ → ℝ) :
    annIter V ℓ 0 g = g := by rfl

/-- Evaluation of `annIter` at `m + 1`. -/
@[simp, grind =]
theorem annIter_succ_apply {V : Type*} [Fintype V] [DecidableEq V] (ℓ m : ℕ) (g : Xi V ℓ → ℝ) :
    annIter V ℓ (m + 1) g = annOp V (ℓ + m) (annIter V ℓ m g) := by rfl

private theorem prod_choose_eq_ite {V : Type*} [Fintype V] {ℓ : ℕ} (η ζ : Xi V ℓ) :
    (∏ x : V, (Nat.choose (η x) (ζ x) : ℝ)) = if ζ = η then 1 else 0 := by
  classical
  by_cases h : ζ = η
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    have hex : ∃ x : V, η x < ζ x := by
      by_contra! hle
      have heq_sum : ∑ x : V, (η x - ζ x) = 0 := by
        have hsub : ∑ x : V, (η x - ζ x) + ∑ x : V, ζ x = ∑ x : V, η x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hle x)
        rw [η.sum_coe_eq, ζ.sum_coe_eq] at hsub; omega
      exact h (Xi.ext fun x ↦ by
        have hx0 := (Finset.sum_eq_zero_iff.mp heq_sum) x (Finset.mem_univ x)
        have hle_x := hle x; omega)
    obtain ⟨x, hx⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [Nat.choose_eq_zero_of_lt hx])

private theorem nat_choose_sub_one_pascal (n j : ℕ) :
    (if 1 ≤ n then (n : ℝ) * (Nat.choose (n - 1) j : ℝ) else 0) =
      ((n : ℝ) - (j : ℝ)) * (Nat.choose n j : ℝ) := by
  cases n with
  | zero => cases j <;> simp
  | succ n =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hj : j ≤ n + 1
    · have hcast := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n j)
      simp only [Nat.cast_mul, Nat.cast_sub hj] at hcast
      rw [mul_comm] at hcast; rw [hcast, mul_comm]
    · have hjgt : n + 1 < j := Nat.lt_of_not_le hj
      simp [Nat.choose_eq_zero_of_lt hjgt, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt hjgt)]

/-- Binomial-coefficient expansion of iterated annihilation operators:
$(\mathfrak{a}_{\ell + m} \circ \cdots \circ \mathfrak{a}_{\ell + 1}) g(\eta) =
m! \sum_{\zeta \in \Xi_\ell} \left(\prod_{x \in V} \binom{\eta_x}{\zeta_x}\right) g(\zeta)$. -/
theorem annIter_apply_eq {V : Type*} [Fintype V] [DecidableEq V] (ℓ m : ℕ) (g : Xi V ℓ → ℝ)
    (η : Xi V (ℓ + m)) :
    annIter V ℓ m g η =
      (m.factorial : ℝ) * ∑ ζ : Xi V ℓ, (∏ x : V, (Nat.choose (η x) (ζ x) : ℝ)) * g ζ := by
  induction m with
  | zero =>
    simp only [annIter_zero_apply, Nat.factorial_zero, Nat.cast_one, one_mul]; symm
    calc ∑ ζ : Xi V ℓ, (∏ x : V, (Nat.choose (η x) (ζ x) : ℝ)) * g ζ
        = ∑ ζ : Xi V ℓ, if ζ = η then g ζ else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [prod_choose_eq_ite]; split_ifs <;> simp
      _ = g η := by simp
  | succ m ih =>
    rw [annIter_succ_apply, annOp_apply]
    have hterm (x : V) : (if hx : 1 ≤ η x then (η x : ℝ) * annIter V ℓ m g (subSite η hx) else 0) =
        (m.factorial : ℝ) * ∑ ζ : Xi V ℓ,
          ((η x : ℝ) - (ζ x : ℝ)) * ((∏ y : V, (Nat.choose (η y) (ζ y) : ℝ)) * g ζ) := by
      by_cases hx : 1 ≤ η x
      · rw [dite_eq_left hx, ih (subSite η hx), ← mul_assoc, mul_comm (η x : ℝ), mul_assoc,
          Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
          ← Finset.mul_prod_erase (Finset.univ : Finset V)
            (fun y ↦ (Nat.choose (η y) (ζ y) : ℝ)) (Finset.mem_univ x)]
        have hrest : ∏ y ∈ Finset.univ.erase x, (Nat.choose (subSite η hx y) (ζ y) : ℝ) =
            ∏ y ∈ Finset.univ.erase x, (Nat.choose (η y) (ζ y) : ℝ) :=
          Finset.prod_congr rfl fun y hy ↦ by rw [subSite_of_ne η hx (Finset.ne_of_mem_erase hy)]
        have hpas := nat_choose_sub_one_pascal (η x) (ζ x)
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hx hnot)] at hpas
        rw [subSite_self, hrest, ← mul_assoc, ← mul_assoc, hpas]; ring
      · rw [dite_eq_right hx]
        refine (mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun ζ _ ↦ ?_))).symm
        have hpas := nat_choose_sub_one_pascal (η x) (ζ x)
        rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hx)] at hpas
        rw [← Finset.mul_prod_erase (Finset.univ : Finset V)
          (fun y ↦ (Nat.choose (η y) (ζ y) : ℝ)) (Finset.mem_univ x),
          ← mul_assoc, ← mul_assoc, hpas.symm, zero_mul, zero_mul]
    simp_rw [hterm]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hcoeff : ∑ ζ : Xi V ℓ, ∑ x : V,
          ((η x : ℝ) - (ζ x : ℝ)) * ((∏ y : V, (Nat.choose (η y) (ζ y) : ℝ)) * g ζ) =
        ((m : ℝ) + 1) * ∑ ζ : Xi V ℓ, (∏ y : V, (Nat.choose (η y) (ζ y) : ℝ)) * g ζ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        η.sum_coe_eq, ζ.sum_coe_eq]; simp only [Nat.cast_add, Nat.cast_one]; ring
    rw [hcoeff, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Lifting a single-site observable $\psi : V \to \mathbb{R}$ via `annIter V 1 m` yields
$m! \sum_{x \in V} \eta_x \psi(x)$. -/
theorem annIter_one_apply {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (ψ : V → ℝ)
    (η : Xi V (1 + m)) :
    annIter V 1 m (fun ξ : Xi V 1 ↦ ψ (equivXiOne ξ)) η =
      (m.factorial : ℝ) * ∑ x : V, (η x : ℝ) * ψ x := by
  rw [annIter_apply_eq]; congr 1; rw [← Equiv.sum_comp (equivXiOne (V := V)).symm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [equivXiOne_symm_apply, equivXiOne_singleSite]
  have hprod : ∏ y : V, (Nat.choose (η y) (singleSite x 1 y) : ℝ) = (η x : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    have hrest : ∏ y ∈ Finset.univ.erase x, (Nat.choose (η y) (singleSite x 1 y) : ℝ) = 1 :=
      Finset.prod_eq_one fun y hy ↦ by rw [singleSite_of_ne (Finset.ne_of_mem_erase hy)]; simp
    rw [hrest, mul_one, singleSite_self, Nat.choose_one_right]
  rw [hprod]

end Annihilation

/-! ### 2. Symmetrization, label erasure, top annihilation, and injectivity -/

section SymmetrizationAndLabelErasure

/-- Symmetrization operator $\mathcal{S}_k : \mathbb{R}^{V^k} \to \mathbb{R}^{V^k}$ averaging over
all label permutations $\sigma \in S_k$. -/
def symmOp (V : Type*) (k : ℕ) : ((Fin k → V) → ℝ) →ₗ[ℝ] ((Fin k → V) → ℝ) where
  toFun φ x := (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (x ∘ σ)
  map_add' _ _ := by ext x; simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    rw [mul_left_comm]

/-- Definitional expansion of `symmOp`. -/
theorem symmOp_def (V : Type*) (k : ℕ) :
    (symmOp V k : ((Fin k → V) → ℝ) → ((Fin k → V) → ℝ)) =
      fun φ x ↦ (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (x ∘ σ) := by rfl

/-- Evaluation formula for `symmOp`. -/
@[simp, grind =]
theorem symmOp_apply {V : Type*} {k : ℕ} (φ : (Fin k → V) → ℝ) (x : Fin k → V) :
    symmOp V k φ x = (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (x ∘ σ) := by rfl

/-- `symmOp V k φ` is invariant under precomposition with any permutation `τ : Perm (Fin k)`. -/
theorem symmOp_comp_perm {V : Type*} {k : ℕ} (φ : (Fin k → V) → ℝ) (x : Fin k → V)
    (τ : Equiv.Perm (Fin k)) : symmOp V k φ (x ∘ τ) = symmOp V k φ x := by
  simp only [symmOp_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by congr 1

/-- `symmOp V k` is idempotent: $\mathcal{S}_k^2 = \mathcal{S}_k$. -/
theorem symmOp_idem (V : Type*) (k : ℕ) (φ : (Fin k → V) → ℝ) :
    symmOp V k (symmOp V k φ) = symmOp V k φ := by
  ext x; rw [symmOp_apply]; simp_rw [fun σ ↦ symmOp_comp_perm φ x σ]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp [Fintype.card_perm, hfac]

/-- `symmOp V k` fixes constant functions. -/
theorem symmOp_const (V : Type*) (k : ℕ) (c : ℝ) : symmOp V k (fun _ ↦ c) = fun _ ↦ c := by
  ext x; have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp [symmOp_apply, Fintype.card_perm, hfac]

/-- Label-erasure map $\Phi_k : V^k \to \Xi_k$ counting particles at each site. -/
def phiConfig (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (x : Fin k → V) : Xi V k where
  toFun v := (Finset.univ.filter fun i : Fin k ↦ x i = v).card
  sum_eq := by simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]; simp

/-- Definitional expansion of `phiConfig`. -/
theorem phiConfig_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (x : Fin k → V) :
    (phiConfig V k x).toFun = fun v ↦ (Finset.univ.filter fun i : Fin k ↦ x i = v).card := by rfl

/-- Evaluation formula for `phiConfig`. -/
@[simp, grind =]
theorem phiConfig_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (x : Fin k → V)
    (v : V) : phiConfig V k x v = (Finset.univ.filter fun i : Fin k ↦ x i = v).card := by rfl

/-- Label erasure is invariant under permuting labels. -/
theorem phiConfig_comp_perm {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (x : Fin k → V)
    (σ : Equiv.Perm (Fin k)) : phiConfig V k (x ∘ σ) = phiConfig V k x := by
  ext v; simp only [phiConfig_apply]; exact Finset.card_equiv σ fun _ ↦ by simp

/-- Functions of the form `f ∘ phiConfig V k` are fixed by `symmOp V k`. -/
theorem symmOp_comp_phiConfig {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (f : Xi V k → ℝ) : symmOp V k (f ∘ phiConfig V k) = f ∘ phiConfig V k := by
  ext x; have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp [symmOp_apply, phiConfig_comp_perm, Fintype.card_perm, hfac]

/-- Appending a particle at site `v` via `Fin.snoc` corresponds under `phiConfig` to `addSite`. -/
theorem phiConfig_snoc {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (x : Fin k → V)
    (v : V) : phiConfig V (k + 1) (Fin.snoc x v) = addSite (phiConfig V k x) v := by
  ext w; simp only [phiConfig_apply, addSite_apply, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases hw : w = v <;> [simp [hw]; simp [hw, Ne.symm hw]]

/-- `phiConfig V k` is surjective onto `Xi V k`. -/
theorem phiConfig_surjective (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Function.Surjective (phiConfig V k) := by
  induction k with
  | zero => exact fun _ ↦ ⟨Fin.elim0, Subsingleton.elim _ _⟩
  | succ k ih =>
    intro η; obtain ⟨v, hv⟩ := η.exists_pos (Nat.zero_lt_succ k)
    obtain ⟨x, hx⟩ := ih (subSite η hv); exact ⟨Fin.snoc x v, by rw [phiConfig_snoc, hx,
      addSite_subSite]⟩

/-- Every site occupied by particle `i` in `x : Fin (k + 1) → V` has positive occupation in
`phiConfig V (k + 1) x`. -/
theorem phiConfig_pos_of_mem {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin (k + 1) → V) (i : Fin (k + 1)) : 1 ≤ phiConfig V (k + 1) x (x i) :=
  phiConfig_apply x (x i) ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Removing the last particle under `phiConfig` matches restricting `x` to `Fin.castSucc`. -/
theorem subSite_phiConfig_castSucc {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin (k + 1) → V) :
    subSite (phiConfig V (k + 1) x) (phiConfig_pos_of_mem x (Fin.last k)) =
      phiConfig V k (x ∘ Fin.castSucc) := by
  have hx : Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last k)) = x := by
    ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  calc subSite (phiConfig V (k + 1) x) (phiConfig_pos_of_mem x (Fin.last k))
      = subSite (phiConfig V (k + 1) (Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last k))))
          (by rw [hx]; exact phiConfig_pos_of_mem x (Fin.last k)) := by congr 1; rw [hx]
    _ = subSite (addSite (phiConfig V k (x ∘ Fin.castSucc)) (x (Fin.last k))) (by simp) := by
          congr 1; exact phiConfig_snoc k (x ∘ Fin.castSucc) (x (Fin.last k))
    _ = phiConfig V k (x ∘ Fin.castSucc) := subSite_addSite _ _

/-- Top-particle annihilation operator $\mathcal{J}_{k+1} : \mathbb{R}^{V^k} \to
\mathbb{R}^{V^{k+1}}$ mapping $\varphi$ to $(x_1, \dots, x_{k+1}) \mapsto \varphi(x_1, \dots,
x_k)$. -/
def topAnnOp (V : Type*) (k : ℕ) : ((Fin k → V) → ℝ) →ₗ[ℝ] ((Fin (k + 1) → V) → ℝ) where
  toFun φ x := φ (x ∘ Fin.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `topAnnOp`. -/
theorem topAnnOp_def (V : Type*) (k : ℕ) :
    (topAnnOp V k : ((Fin k → V) → ℝ) → ((Fin (k + 1) → V) → ℝ)) =
      fun φ x ↦ φ (x ∘ Fin.castSucc) := by rfl

/-- Evaluation formula for `topAnnOp`. -/
@[simp, grind =]
theorem topAnnOp_apply {V : Type*} {k : ℕ} (φ : (Fin k → V) → ℝ) (x : Fin (k + 1) → V) :
    topAnnOp V k φ x = φ (x ∘ Fin.castSucc) := by rfl

private def castSuccPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun i := Fin.lastCases (Fin.last k) (fun j ↦ (τ j).castSucc) i
  invFun i := Fin.lastCases (Fin.last k) (fun j ↦ (τ.symm j).castSucc) i
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i

private theorem castSuccPerm_castSucc {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    castSuccPerm τ j.castSucc = (τ j).castSucc := by simp [castSuccPerm]

/-- Symmetrization absorption identity $\mathcal{S}_{k+1} \mathcal{J}_{k+1} \mathcal{S}_k =
\mathcal{S}_{k+1} \mathcal{J}_{k+1}$. -/
theorem symmOp_topAnnOp_symmOp (V : Type*) (k : ℕ) (φ : (Fin k → V) → ℝ) :
    symmOp V (k + 1) (topAnnOp V k (symmOp V k φ)) = symmOp V (k + 1) (topAnnOp V k φ) := by
  ext x; simp only [symmOp_apply, topAnnOp_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinner (τ : Equiv.Perm (Fin k)) : ∑ σ : Equiv.Perm (Fin (k + 1)),
        ((k + 1).factorial : ℝ)⁻¹ * ((k.factorial : ℝ)⁻¹ * φ (((x ∘ σ) ∘ Fin.castSucc) ∘ τ)) =
      (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (k + 1)),
        ((k + 1).factorial : ℝ)⁻¹ * φ ((x ∘ σ) ∘ Fin.castSucc) := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulRight (castSuccPerm τ)) _ _ fun σ ↦ ?_
    have heq : ((x ∘ σ) ∘ Fin.castSucc) ∘ τ =
        (x ∘ ⇑((Equiv.mulRight (castSuccPerm τ)) σ)) ∘ Fin.castSucc := by
      ext j; simp [castSuccPerm_castSucc]
    rw [heq]; ring
  simp_rw [hinner]; rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

/-- Labeled representation of the annihilation operator: for all $g \in \mathbb{R}^{\Xi_k}$,
$(\mathfrak{a}_{k+1} g) \circ \Phi_{k+1} = (k + 1) \mathcal{S}_{k+1} \mathcal{J}_{k+1}
(g \circ \Phi_k)$. -/
theorem annOp_comp_phiConfig {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (g : Xi V k → ℝ) :
    (annOp V k g) ∘ phiConfig V (k + 1) =
      ((k : ℝ) + 1) • symmOp V (k + 1) (topAnnOp V k (g ∘ phiConfig V k)) := by
  ext x; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, symmOp_apply, topAnnOp_apply]
  let e : Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) :=
    Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (Equiv.swap 0 (Fin.last k)))
  have he_last (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) : e (i, τ) (Fin.last k) = i := by
    simp [e, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
  have he_sub (i : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
      phiConfig V k ((x ∘ ⇑(e (i, τ))) ∘ Fin.castSucc) =
        subSite (phiConfig V (k + 1) x) (phiConfig_pos_of_mem x i) := by
    ext v; have h1 := congrArg (fun ξ : Xi V k ↦ ξ v) (subSite_phiConfig_castSucc (x ∘ ⇑(e (i, τ))))
    simpa [subSite_apply, phiConfig_comp_perm, he_last] using h1.symm
  have hsum_perm : ∑ σ : Equiv.Perm (Fin (k + 1)), g (phiConfig V k ((x ∘ σ) ∘ Fin.castSucc)) =
      (k.factorial : ℝ) *
        ∑ i : Fin (k + 1), g (subSite (phiConfig V (k + 1) x) (phiConfig_pos_of_mem x i)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp_rw [he_sub]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfib : ∑ i : Fin (k + 1), g (subSite (phiConfig V (k + 1) x) (phiConfig_pos_of_mem x i)) =
      annOp V k g (phiConfig V (k + 1) x) := by
    rw [annOp_apply, ← Finset.sum_fiberwise Finset.univ x]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 1 ≤ phiConfig V (k + 1) x v
    · rw [dite_eq_left hv]
      have hconst : ∀ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ x j = v),
          g (subSite (phiConfig V (k + 1) x) (phiConfig_pos_of_mem x i)) =
            g (subSite (phiConfig V (k + 1) x) hv) :=
        fun _ hi ↦ by cases (Finset.mem_filter.mp hi).2; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← phiConfig_apply]
    · rw [dite_eq_right hv]; exact Finset.sum_eq_zero fun i hi ↦
        (hv ((Finset.mem_filter.mp hi).2 ▸ phiConfig_pos_of_mem x i)).elim
  rw [hsum_perm, hfib]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp

/-- Injectivity of `topAnnOp V k` when `V` is nonempty. -/
theorem topAnnOp_injective {V : Type*} [Nonempty V] (k : ℕ) :
    Function.Injective (topAnnOp V k) := fun _ _ h ↦ by
  ext y; simpa [topAnnOp_apply] using congrArg (fun ψ ↦ ψ (Fin.snoc y (Classical.arbitrary V))) h

/-- Injectivity of `topAnnOp V (k + 1)` without assuming `[Nonempty V]`. -/
theorem topAnnOp_injective_succ {V : Type*} (k : ℕ) :
    Function.Injective (topAnnOp V (k + 1)) := fun _ _ h ↦ by
  ext y; simpa [topAnnOp_apply] using congrArg (fun ψ ↦ ψ (Fin.snoc y (y 0))) h

/-- Injectivity of the annihilation operator `annOp V k` when `V` is nonempty. -/
theorem annOp_injective {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ) :
    Function.Injective (annOp V k) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  have hclaim : ∀ m : ℕ, ∀ ξ : Xi V k,
      k - Finset.univ.sup' Finset.univ_nonempty ξ = m → g ξ = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ξ hm
      obtain ⟨y, _, hy_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := V)) ξ
      have h0 : annOp V k g (addSite ξ y) = 0 := congrFun hg (addSite ξ y)
      rw [annOp_apply] at h0
      have hrest : ∀ x ∈ Finset.univ.erase y, (if hx : 1 ≤ addSite ξ y x then
            (addSite ξ y x : ℝ) * g (subSite (addSite ξ y) hx) else 0) = 0 := fun x hx_mem ↦ by
        have hxy : x ≠ y := Finset.ne_of_mem_erase hx_mem
        by_cases hx_pos : 1 ≤ addSite ξ y x
        · rw [dite_eq_left hx_pos]; let ζ : Xi V k := subSite (addSite ξ y) hx_pos
          have hx_ξ : 1 ≤ ξ x := by rwa [addSite_of_ne ξ hxy] at hx_pos
          have hsum_le : ξ x + ξ y ≤ k := by
            have hle := Finset.add_sum_erase (Finset.univ : Finset V) (fun z ↦ ξ z)
              (Finset.mem_univ y)
            have hx_le := Finset.single_le_sum (f := fun z ↦ ξ z) (fun _ _ ↦ Nat.zero_le _) hx_mem
            have hk := ξ.sum_coe_eq; omega
          have hζy : ζ y = ξ y + 1 := by
            dsimp only [ζ]; rw [subSite_of_ne _ hx_pos (Ne.symm hxy), addSite_self]
          have hsup_ge : ξ y + 1 ≤ Finset.univ.sup' Finset.univ_nonempty ζ :=
            hζy ▸ Finset.le_sup' (fun z : V ↦ ζ z) (Finset.mem_univ y)
          rw [ih _ (by omega) ζ rfl, mul_zero]
        · rw [dite_eq_right hx_pos]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), Finset.sum_eq_zero hrest, add_zero] at h0
      have hy_pos : 1 ≤ addSite ξ y y := by simp
      rw [dite_eq_left hy_pos, subSite_addSite] at h0
      have hne : (addSite ξ y y : ℝ) ≠ 0 := by
        simp only [addSite_self, Nat.cast_add, Nat.cast_one]; positivity
      exact (mul_eq_zero.mp h0).resolve_left hne
  ext ξ; exact hclaim _ ξ rfl

/-- Injectivity of the iterated annihilation operator `annIter V ℓ m` when `V` is nonempty. -/
theorem annIter_injective {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (ℓ m : ℕ) :
    Function.Injective (annIter V ℓ m) := by
  induction m with
  | zero => rw [annIter_zero]; exact Function.injective_id
  | succ m ih => rw [annIter_succ, LinearMap.coe_comp]; exact (annOp_injective (ℓ + m)).comp ih

end SymmetrizationAndLabelErasure

/-! ### 3. Labeled SIP generators, lookdown intertwining, and SIP intertwining -/

section LabeledGeneratorsAndIntertwining

private theorem function_update_eq_update_iff {V : Type*} {k : ℕ} {x : Fin k → V}
    {i₁ i₂ : Fin k} {y₁ y₂ : V} (hy₁ : y₁ ≠ x i₁) :
    Function.update x i₁ y₁ = Function.update x i₂ y₂ ↔ i₁ = i₂ ∧ y₁ = y₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := congrFun heq i₁; rw [Function.update_self] at h1
  by_cases hi : i₁ = i₂
  · subst hi; rw [Function.update_self] at h1; exact ⟨rfl, h1⟩
  · rw [Function.update_of_ne hi] at h1; exact (hy₁ h1).elim

private theorem function_update_comp_perm {V : Type*} {k : ℕ} (x : Fin k → V) (i : Fin k)
    (y : V) (σ : Equiv.Perm (Fin k)) :
    Function.update (x ∘ σ) (σ.symm i) y = Function.update x i y ∘ σ := by
  ext j; by_cases hj : j = σ.symm i
  · subst hj; simp
  · simp [Function.update_of_ne hj, Function.update_of_ne (fun h ↦ hj (σ.eq_symm_apply.mpr h))]

private theorem function_update_comp_swap {V : Type*} {k : ℕ} (x : Fin k → V) (a b : Fin k) :
    Function.update x a (x b) ∘ ⇑(Equiv.swap a b) = Function.update x a (x b) := by
  ext j; by_cases hab : a = b
  · subst hab; simp
  · simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs with h1 h2
    · subst h1; simp [Function.update_of_ne (Ne.symm hab)]
    · subst h2; simp [Function.update_of_ne h1]
    · simp [Function.update_of_ne h1]

private theorem labeledRate_eq_sum_aux {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x x' : Fin k → V) (w : Fin k → V → ℝ) :
    (if x = x' then 0 else ∑ i : Fin k, ∑ y : V,
        if y ≠ x i ∧ x' = Function.update x i y then w i y else 0) =
      ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then w i y else 0 := by
  by_cases heq : x = x'
  · subst heq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have hval := congrFun h.2 i; rw [Function.update_self] at hval; exact (h.1 hval.symm).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]

private theorem labeledRate_apply_update_aux {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin k → V) {i : Fin k} {y : V} (hy : y ≠ x i) (w : Fin k → V → ℝ) :
    (∑ i' : Fin k, ∑ y' : V,
      if y' ≠ x i' ∧ Function.update x i y = Function.update x i' y' then w i' y' else 0) =
      w i y := by
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · rw [Finset.sum_eq_single y _ (fun h ↦ (h (Finset.mem_univ y)).elim)]
    · simp [hy]
    · exact fun y' _ hy' ↦ ite_eq_right_iff.mpr fun h ↦
        (hy' ((function_update_eq_update_iff hy).mp h.2).2.symm).elim
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hi' ((function_update_eq_update_iff hy).mp h.2).1.symm).elim

private theorem labeledGen_apply_aux {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin k → V) (w : Fin k → V → ℝ) (φ : (Fin k → V) → ℝ) :
    (∑ x' : Fin k → V,
      (∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then w i y else 0) *
        (φ x' - φ x)) =
      ∑ i : Fin k, ∑ y : V, w i y * (φ (Function.update x i y) - φ x) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ≠ x i
  · rw [Finset.sum_eq_single (Function.update x i y) (fun x' _ hx' ↦ by simp [hx'])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hy]
  · cases not_ne_iff.mp hy; simp

/-- Transition rates of the symmetric labeled $\mathrm{SIP}_k(G, \alpha)$, vanishing on the
diagonal. -/
def symLabeledRate {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (x x' : Fin k → V) : ℝ :=
  if x = x' then 0 else ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then
    c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) else 0

/-- Definitional expansion of `symLabeledRate`. -/
theorem symLabeledRate_def {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) :
    symLabeledRate c α k = fun x x' ↦ if x = x' then 0 else
      ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then
        c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) else 0 := by rfl

/-- Diagonal entries of `symLabeledRate` vanish. -/
@[simp]
theorem symLabeledRate_self {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (x : Fin k → V) : symLabeledRate c α k x x = 0 := by simp [symLabeledRate]

/-- Unconditional double-sum representation of `symLabeledRate c α k x x'`. -/
theorem symLabeledRate_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) (x x' : Fin k → V) :
    symLabeledRate c α k x x' = ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then
      c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) else 0 :=
  labeledRate_eq_sum_aux x x' _

/-- Evaluation of `symLabeledRate` on a single-particle update `Function.update x i y` (`y ≠ x i`).
-/
theorem symLabeledRate_apply_update {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) {k : ℕ} (x : Fin k → V) {i : Fin k} {y : V} (hy : y ≠ x i) :
    symLabeledRate c α k x (Function.update x i y) =
      c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) := by
  rw [symLabeledRate_eq_sum]; exact labeledRate_apply_update_aux x hy _

/-- Off-diagonal nonnegativity of `symLabeledRate` under nonnegative edge and site weights. -/
theorem hasNonnegOffDiag_symLabeledRate_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ u v, 0 ≤ c u v) (hα : ∀ v, 0 ≤ α v) :
    ProbabilityTheory.HasNonnegOffDiag (symLabeledRate c α k) := fun x x' _ ↦ by
  rw [symLabeledRate_eq_sum]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs; · exact mul_nonneg (hc (x i) y) (add_nonneg (hα y) (Nat.cast_nonneg _))
  · exact le_rfl

/-- Off-diagonal nonnegativity of `symLabeledRate` under nonnegative edge weights and positive site
weights. -/
theorem hasNonnegOffDiag_symLabeledRate {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ u v, 0 ≤ c u v) (hα : ∀ v, 0 < α v) :
    ProbabilityTheory.HasNonnegOffDiag (symLabeledRate c α k) :=
  hasNonnegOffDiag_symLabeledRate_of_nonneg k hc fun v ↦ (hα v).le

/-- Infinitesimal generator $\mathcal{L}_k$ of the symmetric labeled $\mathrm{SIP}_k(G, \alpha)$.
-/
def symLabeledGen {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ)
    (φ : (Fin k → V) → ℝ) (x : Fin k → V) : ℝ :=
  ProbabilityTheory.jumpGenerator (symLabeledRate c α k) φ x

/-- Definitional expansion of `symLabeledGen`. -/
theorem symLabeledGen_def {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (φ : (Fin k → V) → ℝ) :
    symLabeledGen c α k φ =
      fun x ↦ ProbabilityTheory.jumpGenerator (symLabeledRate c α k) φ x := by rfl

/-- Identification of `symLabeledGen c α k` with
`ProbabilityTheory.jumpGenerator (symLabeledRate c α k)`. -/
theorem symLabeledGen_eq_jumpGenerator {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) :
    symLabeledGen c α k = ProbabilityTheory.jumpGenerator (symLabeledRate c α k) := by rfl

/-- Evaluation formula for the symmetric labeled generator `symLabeledGen`. -/
@[simp, grind =]
theorem symLabeledGen_apply {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (φ : (Fin k → V) → ℝ) (x : Fin k → V) :
    symLabeledGen c α k φ x = ∑ i : Fin k, ∑ y : V,
      c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) *
        (φ (Function.update x i y) - φ x) := by
  simp only [symLabeledGen, ProbabilityTheory.jumpGenerator_apply, symLabeledRate_eq_sum]
  exact labeledGen_apply_aux x _ φ

/-- Transition rates of the lookdown process for $\mathrm{SIP}_k(G, \alpha)$, vanishing on the
diagonal. -/
def lookdownRate {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ)
    (x x' : Fin k → V) : ℝ :=
  if x = x' then 0 else ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then
    c (x i) y * (α y + 2 * ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = y).card : ℝ)) else 0

/-- Definitional expansion of `lookdownRate`. -/
theorem lookdownRate_def {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) :
    lookdownRate c α k = fun x x' ↦ if x = x' then 0 else
      ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then
        c (x i) y * (α y + 2 * ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = y).card : ℝ))
      else 0 := by rfl

/-- Diagonal entries of `lookdownRate` vanish. -/
@[simp]
theorem lookdownRate_self {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (x : Fin k → V) : lookdownRate c α k x x = 0 := by simp [lookdownRate]

/-- Unconditional double-sum representation of `lookdownRate c α k x x'`. -/
theorem lookdownRate_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (x x' : Fin k → V) :
    lookdownRate c α k x x' = ∑ i : Fin k, ∑ y : V, if y ≠ x i ∧ x' = Function.update x i y then
      c (x i) y * (α y + 2 * ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = y).card : ℝ))
      else 0 := labeledRate_eq_sum_aux x x' _

/-- Evaluation of `lookdownRate` on a single-particle update `Function.update x i y` (`y ≠ x i`).
-/
theorem lookdownRate_apply_update {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) {k : ℕ} (x : Fin k → V) {i : Fin k} {y : V} (hy : y ≠ x i) :
    lookdownRate c α k x (Function.update x i y) =
      c (x i) y * (α y + 2 * ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = y).card : ℝ)) := by
  rw [lookdownRate_eq_sum]; exact labeledRate_apply_update_aux x hy _

/-- Off-diagonal nonnegativity of `lookdownRate` under nonnegative edge and site weights. -/
theorem hasNonnegOffDiag_lookdownRate_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ u v, 0 ≤ c u v) (hα : ∀ v, 0 ≤ α v) :
    ProbabilityTheory.HasNonnegOffDiag (lookdownRate c α k) := fun x x' _ ↦ by
  rw [lookdownRate_eq_sum]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hc (x i) y) (add_nonneg (hα y) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  · exact le_rfl

/-- Off-diagonal nonnegativity of `lookdownRate` under nonnegative edge weights and positive site
weights. -/
theorem hasNonnegOffDiag_lookdownRate {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ u v, 0 ≤ c u v) (hα : ∀ v, 0 < α v) :
    ProbabilityTheory.HasNonnegOffDiag (lookdownRate c α k) :=
  hasNonnegOffDiag_lookdownRate_of_nonneg k hc fun v ↦ (hα v).le

/-- Infinitesimal generator $\widehat{\mathcal{L}}_k$ of the lookdown process. -/
def lookdownGen {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ)
    (φ : (Fin k → V) → ℝ) (x : Fin k → V) : ℝ :=
  ProbabilityTheory.jumpGenerator (lookdownRate c α k) φ x

/-- Definitional expansion of `lookdownGen`. -/
theorem lookdownGen_def {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (φ : (Fin k → V) → ℝ) :
    lookdownGen c α k φ =
      fun x ↦ ProbabilityTheory.jumpGenerator (lookdownRate c α k) φ x := by rfl

/-- Identification of `lookdownGen c α k` with
`ProbabilityTheory.jumpGenerator (lookdownRate c α k)`. -/
theorem lookdownGen_eq_jumpGenerator {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) :
    lookdownGen c α k = ProbabilityTheory.jumpGenerator (lookdownRate c α k) := by rfl

/-- Evaluation formula for the lookdown generator `lookdownGen`. -/
@[simp, grind =]
theorem lookdownGen_apply {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (φ : (Fin k → V) → ℝ) (x : Fin k → V) :
    lookdownGen c α k φ x = ∑ i : Fin k, ∑ y : V,
      c (x i) y * (α y + 2 * ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = y).card : ℝ)) *
        (φ (Function.update x i y) - φ x) := by
  simp only [lookdownGen, ProbabilityTheory.jumpGenerator_apply, lookdownRate_eq_sum]
  exact labeledGen_apply_aux x _ φ

private theorem card_filter_lt_castSucc {V : Type*} [DecidableEq V] {k : ℕ}
    (x : Fin (k + 1) → V) (i : Fin k) (y : V) :
    (Finset.univ.filter fun j : Fin (k + 1) ↦ j < i.castSucc ∧ x j = y).card =
      (Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j.castSucc = y).card :=
  Finset.card_bij (fun j hj ↦ ⟨j.1, lt_trans (Finset.mem_filter.mp hj).2.1 i.isLt⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨j.castSucc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

private theorem card_filter_lt_last {V : Type*} [DecidableEq V] {k : ℕ}
    (x : Fin (k + 1) → V) (y : V) :
    (Finset.univ.filter fun j : Fin (k + 1) ↦ j < Fin.last k ∧ x j = y).card =
      (Finset.univ.filter fun j : Fin k ↦ x j.castSucc = y).card :=
  Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.castSucc_lt_last j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

/-- Lookdown intertwining identity
$\mathcal{J}_{k+1} \widehat{\mathcal{L}}_k = \widehat{\mathcal{L}}_{k+1} \mathcal{J}_{k+1}$. -/
theorem topAnnOp_lookdownGen {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) (φ : (Fin k → V) → ℝ) :
    topAnnOp V k (lookdownGen c α k φ) = lookdownGen c α (k + 1) (topAnnOp V k φ) := by
  ext x; rw [topAnnOp_apply, lookdownGen_apply, lookdownGen_apply, Fin.sum_univ_castSucc]
  have hlast : ∑ y : V, c (x (Fin.last k)) y *
      (α y + 2 * ((Finset.univ.filter fun j : Fin (k + 1) ↦ j < Fin.last k ∧ x j = y).card : ℝ)) *
      (topAnnOp V k φ (Function.update x (Fin.last k) y) - topAnnOp V k φ x) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      have hupd : Function.update x (Fin.last k) y ∘ Fin.castSucc = x ∘ Fin.castSucc := by
        ext j; simp [(Fin.castSucc_lt_last j).ne]
      simp [hupd]
  rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hupd : Function.update x i.castSucc y ∘ Fin.castSucc =
      Function.update (x ∘ Fin.castSucc) i y := by
    ext j; by_cases hj : j = i <;> [simp [hj]; simp [Function.update_of_ne hj,
      Fin.castSucc_inj.ne.mpr hj]]
  simp [hupd, card_filter_lt_castSucc x i y]

private theorem phiConfig_update_eq_moveParticle {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (x : Fin k → V) (i : Fin k) (y : V) :
    phiConfig V k (Function.update x i y) = moveParticle (phiConfig V k x) (x i) y := by
  by_cases hy : y = x i
  · subst hy; simp [Function.update_eq_self]
  · have hpos : 1 ≤ phiConfig V k x (x i) :=
      phiConfig_apply x (x i) ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        rfl⟩⟩
    ext v; rw [moveParticle_apply_of_pos hpos (Ne.symm hy)]
    simp only [phiConfig_apply, Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, (if Function.update x i y j = v then 1 else 0) =
        ∑ j ∈ Finset.univ.erase i, (if x j = v then 1 else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    have hsplit (w : V) : ∑ j : Fin k, (if x j = w then 1 else 0) =
        (if x i = w then 1 else 0) + ∑ j ∈ Finset.univ.erase i, (if x j = w then 1 else 0) :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin k))
        (fun j ↦ if x j = w then 1 else 0) (Finset.mem_univ i)).symm
    by_cases hvx : v = x i
    · subst hvx; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsplit (x i)]; simp
    · by_cases hvy : v = y
      · rw [hvy] at hvx ⊢; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvx),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsplit y]; simp [Ne.symm hvx, add_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hvy)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvx),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvy), hsplit v]; simp [Ne.symm hvx]

/-- Projection identity $\mathcal{L}_k(f \circ \Phi_k) = (L_k f) \circ \Phi_k$ relating the
symmetric labeled generator and the unlabeled SIP generator. -/
theorem symLabeledGen_comp_phiConfig {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) (f : Xi V k → ℝ) :
    symLabeledGen c α k (f ∘ phiConfig V k) = (sipGen c α k f) ∘ phiConfig V k := by
  ext x; simp only [symLabeledGen_apply, Function.comp_apply, sipGen_apply]
  have hterm (i : Fin k) (y : V) :
      c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) *
        (f (phiConfig V k (Function.update x i y)) - f (phiConfig V k x)) =
      c (x i) y * (α y + (phiConfig V k x y : ℝ)) *
        (f (moveParticle (phiConfig V k x) (x i) y) - f (phiConfig V k x)) := by
    rw [phiConfig_update_eq_moveParticle, phiConfig_apply]
  simp_rw [hterm]; rw [← Finset.sum_fiberwise Finset.univ x]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun j : Fin k ↦ x j = v),
      ∑ y : V, c (x i) y * (α y + (phiConfig V k x y : ℝ)) *
          (f (moveParticle (phiConfig V k x) (x i) y) - f (phiConfig V k x)) =
        ∑ y : V, c v y * (α y + (phiConfig V k x y : ℝ)) *
          (f (moveParticle (phiConfig V k x) v y) - f (phiConfig V k x)) :=
    fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← phiConfig_apply]

private theorem symLabeledGen_comp_perm {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) (φ : (Fin k → V) → ℝ) (x : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    symLabeledGen c α k φ (x ∘ σ) = symLabeledGen c α k (fun z ↦ φ (z ∘ σ)) x := by
  simp only [symLabeledGen_apply]; rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hcard : (Finset.univ.filter fun j : Fin k ↦ x (σ j) = y).card =
      (Finset.univ.filter fun j : Fin k ↦ x j = y).card := Finset.card_equiv σ fun _ ↦ by simp
  dsimp only [Function.comp_apply]; rw [Equiv.apply_symm_apply, hcard, function_update_comp_perm]

/-- Commutation of symmetrization and the symmetric labeled generator:
$\mathcal{S}_k \mathcal{L}_k = \mathcal{L}_k \mathcal{S}_k$. -/
theorem symmOp_symLabeledGen {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) (φ : (Fin k → V) → ℝ) :
    symmOp V k (symLabeledGen c α k φ) = symLabeledGen c α k (symmOp V k φ) := by
  ext x; rw [symmOp_apply, symLabeledGen_apply]
  simp_rw [symLabeledGen_comp_perm c α k φ x, symLabeledGen_apply, symmOp_apply]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin k, ∑ σ : Equiv.Perm (Fin k), ∑ y : V,
      c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) *
        (φ (Function.update x i y ∘ σ) - φ (x ∘ σ))) =
      ∑ i : Fin k, ∑ y : V, ∑ σ : Equiv.Perm (Fin k),
        c (x i) y * (α y + ((Finset.univ.filter fun j : Fin k ↦ x j = y).card : ℝ)) *
          (φ (Function.update x i y ∘ σ) - φ (x ∘ σ)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← mul_sub]; ring

private theorem sum_filter_lt_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin k → V) (P : Fin k → Prop) [DecidablePred P] (a : Fin k) (hPa : ¬ P a)
    (F : V → ℝ) :
    (∑ y : V, ((Finset.univ.filter fun b : Fin k ↦ P b ∧ x b = y).card : ℝ) * F y) =
      ∑ b : Fin k, if a ≠ b ∧ P b then F (x b) else 0 := by
  have hcard (y : V) : ((Finset.univ.filter fun b : Fin k ↦ P b ∧ x b = y).card : ℝ) =
      ∑ b : Fin k, if P b ∧ x b = y then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcard, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hPb : P b
  · rw [Finset.sum_eq_single (x b) (fun _ _ hy ↦ by simp [Ne.symm hy])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [show a ≠ b from fun h ↦ hPa (h ▸ hPb), hPb]
  · simp [hPb]

private theorem sum_filter_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (x : Fin k → V) (a : Fin k) (F : V → ℝ) (hFa : F (x a) = 0) :
    (∑ y : V, ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ) * F y) =
      ∑ b : Fin k, if a ≠ b then F (x b) else 0 := by
  have hcard (y : V) : ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ) =
      ∑ b : Fin k, if x b = y then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcard, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (x b) (fun _ _ hy ↦ by simp [Ne.symm hy])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hab : a = b <;> [simp [hab ▸ hFa, hab]; simp [hab]]

private theorem sum_perm_lt_add_gt {k : ℕ} (a b : Fin k) (hab : a ≠ b)
    (f : Equiv.Perm (Fin k) → ℝ) :
    (∑ σ : Equiv.Perm (Fin k), if σ.symm b < σ.symm a then f σ else 0) +
        (∑ σ : Equiv.Perm (Fin k), if σ.symm a < σ.symm b then f σ else 0) =
      ∑ σ : Equiv.Perm (Fin k), f σ := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rcases lt_or_gt_of_ne (fun h ↦ hab (σ.symm.injective h).symm) with h1 | h2 <;>
    [simp [h1, lt_asymm h1]; simp [h2, lt_asymm h2]]

/-- Symmetrization of the lookdown generator:
$\mathcal{S}_k \widehat{\mathcal{L}}_k = \mathcal{L}_k \mathcal{S}_k$ for all $k \in \mathbb{N}$
when edge weights are symmetric. -/
theorem symmOp_lookdownGen {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (α : V → ℝ) (k : ℕ) (φ : (Fin k → V) → ℝ) :
    symmOp V k (lookdownGen c α k φ) = symLabeledGen c α k (symmOp V k φ) := by
  ext x; rw [symmOp_apply, symLabeledGen_apply]; simp_rw [symmOp_apply]
  have hlhs (σ : Equiv.Perm (Fin k)) : lookdownGen c α k φ (x ∘ σ) =
      (∑ a : Fin k, ∑ y : V, c (x a) y * α y * (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) +
      ∑ a : Fin k, ∑ b : Fin k, if a ≠ b ∧ σ.symm b < σ.symm a then
        2 * c (x a) (x b) * (φ (Function.update x a (x b) ∘ σ) - φ (x ∘ σ)) else 0 := by
    rw [lookdownGen_apply, ← Equiv.sum_comp σ.symm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcard (y : V) : (Finset.univ.filter fun j : Fin k ↦ j < σ.symm a ∧ x (σ j) = y).card =
        (Finset.univ.filter fun b : Fin k ↦ σ.symm b < σ.symm a ∧ x b = y).card :=
      Finset.card_equiv σ fun _ ↦ by simp
    have hsplit : (∑ y : V, c ((x ∘ σ) (σ.symm a)) y *
          (α y + 2 * ((Finset.univ.filter fun j : Fin k ↦
            j < σ.symm a ∧ (x ∘ σ) j = y).card : ℝ)) *
          (φ (Function.update (x ∘ σ) (σ.symm a) y) - φ (x ∘ σ))) =
        (∑ y : V, c (x a) y * α y * (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) +
        ∑ y : V, ((Finset.univ.filter fun b : Fin k ↦ σ.symm b < σ.symm a ∧ x b = y).card : ℝ) *
          (2 * c (x a) y * (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Function.comp_apply, Equiv.apply_symm_apply, function_update_comp_perm, hcard y]
      ring
    rw [hsplit]; congr 1
    exact sum_filter_lt_eq_sum x (fun b ↦ σ.symm b < σ.symm a) a (lt_irrefl _) _
  have hrhs_pull : ∑ a : Fin k, ∑ y : V,
        c (x a) y * (α y + ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ)) *
          ((k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (Function.update x a y ∘ σ) -
            (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (x ∘ σ)) =
      (k.factorial : ℝ)⁻¹ * ((∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k, ∑ y : V,
          c (x a) y * α y * (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) +
        ∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k, ∑ b : Fin k, if a ≠ b then
          c (x a) (x b) * (φ (Function.update x a (x b) ∘ σ) - φ (x ∘ σ)) else 0) := by
    have hinner (a : Fin k) :
        (∑ y : V, c (x a) y * (α y + ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ)) *
          ((k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (Function.update x a y ∘ σ) -
            (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (x ∘ σ))) =
        (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), ∑ y : V,
          c (x a) y * (α y + ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ)) *
            (φ (Function.update x a y ∘ σ) - φ (x ∘ σ)) := by
      have ht (y : V) :
          c (x a) y * (α y + ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ)) *
            ((k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (Function.update x a y ∘ σ) -
              (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), φ (x ∘ σ)) =
          (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
            c (x a) y * (α y + ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ)) *
              (φ (Function.update x a y ∘ σ) - φ (x ∘ σ)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      simp_rw [ht]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hinner]; rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit : (∑ y : V, c (x a) y *
          (α y + ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ)) *
          (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) =
        (∑ y : V, c (x a) y * α y * (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) +
        ∑ y : V, ((Finset.univ.filter fun b : Fin k ↦ x b = y).card : ℝ) *
          (c (x a) y * (φ (Function.update x a y ∘ σ) - φ (x ∘ σ))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]; congr 1; exact sum_filter_eq_sum x a _ (by simp [Function.update_eq_self])
  simp_rw [hlhs, Finset.sum_add_distrib]; rw [hrhs_pull]; congr 2
  have hpos_eq : ∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k, ∑ b : Fin k,
        (if a ≠ b ∧ σ.symm b < σ.symm a then
          2 * c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0) =
      ∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k, ∑ b : Fin k,
        (if a ≠ b then c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · have hswap := Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b))
          (fun σ : Equiv.Perm (Fin k) ↦
            if σ.symm b < σ.symm a then c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0)
          (fun σ : Equiv.Perm (Fin k) ↦
            if σ.symm a < σ.symm b then c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0)
          fun σ ↦ by
            have ha : (Equiv.swap a b * σ).symm a = σ.symm b := by simp [Equiv.Perm.mul_def]
            have hb : (Equiv.swap a b * σ).symm b = σ.symm a := by simp [Equiv.Perm.mul_def]
            have hc' : Function.update x a (x b) ∘ ⇑(Equiv.swap a b * σ) =
                Function.update x a (x b) ∘ σ := by
              rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, function_update_comp_swap]
            dsimp only [Equiv.coe_mulLeft]; simp only [ha, hb]; rw [hc']
      calc (∑ σ : Equiv.Perm (Fin k), if a ≠ b ∧ σ.symm b < σ.symm a then
              2 * c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0)
          = (∑ σ : Equiv.Perm (Fin k), if σ.symm b < σ.symm a then
                c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0) +
              (∑ σ : Equiv.Perm (Fin k), if σ.symm a < σ.symm b then
                c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0) := by
            rw [← hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases hlt : σ.symm b < σ.symm a <;> [(simp [hab, hlt]; ring); simp [hab, hlt]]
        _ = ∑ σ : Equiv.Perm (Fin k),
              if a ≠ b then c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0 := by
            rw [sum_perm_lt_add_gt a b hab]; simp [hab]
  have hneg_eq : ∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k, ∑ b : Fin k,
        (if a ≠ b ∧ σ.symm b < σ.symm a then 2 * c (x a) (x b) * φ (x ∘ σ) else 0) =
      ∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k, ∑ b : Fin k,
        (if a ≠ b then c (x a) (x b) * φ (x ∘ σ) else 0) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hswap_ab : (∑ a : Fin k, ∑ b : Fin k,
          if a ≠ b ∧ σ.symm b < σ.symm a then c (x a) (x b) * φ (x ∘ σ) else 0) =
        ∑ a : Fin k, ∑ b : Fin k,
          if a ≠ b ∧ σ.symm a < σ.symm b then c (x a) (x b) * φ (x ∘ σ) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a = b <;> [simp [hab]; simp [hab, Ne.symm hab, hc (x b) (x a)]]
    calc (∑ a : Fin k, ∑ b : Fin k,
            if a ≠ b ∧ σ.symm b < σ.symm a then 2 * c (x a) (x b) * φ (x ∘ σ) else 0)
        = (∑ a : Fin k, ∑ b : Fin k,
            if a ≠ b ∧ σ.symm b < σ.symm a then c (x a) (x b) * φ (x ∘ σ) else 0) +
          (∑ a : Fin k, ∑ b : Fin k,
            if a ≠ b ∧ σ.symm a < σ.symm b then c (x a) (x b) * φ (x ∘ σ) else 0) := by
          rw [← hswap_ab, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ a : Fin k, ∑ b : Fin k, if a ≠ b then c (x a) (x b) * φ (x ∘ σ) else 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a = b
          · subst hab; simp
          · rcases lt_or_gt_of_ne (fun h ↦ hab (σ.symm.injective h).symm) with h1 | h2 <;>
              [simp [hab, h1, lt_asymm h1]; simp [hab, h2, lt_asymm h2]]
  have hpL (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
      (if a ≠ b ∧ σ.symm b < σ.symm a then
        2 * c (x a) (x b) * (φ (Function.update x a (x b) ∘ σ) - φ (x ∘ σ)) else 0) =
      (if a ≠ b ∧ σ.symm b < σ.symm a then
        2 * c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0) -
      (if a ≠ b ∧ σ.symm b < σ.symm a then 2 * c (x a) (x b) * φ (x ∘ σ) else 0) := by
    split_ifs <;> ring
  have hpR (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
      (if a ≠ b then c (x a) (x b) * (φ (Function.update x a (x b) ∘ σ) - φ (x ∘ σ)) else 0) =
      (if a ≠ b then c (x a) (x b) * φ (Function.update x a (x b) ∘ σ) else 0) -
      (if a ≠ b then c (x a) (x b) * φ (x ∘ σ) else 0) := by split_ifs <;> ring
  simp_rw [hpL, hpR, Finset.sum_sub_distrib]; rw [hpos_eq, hneg_eq]

/-- Projection of the symmetrized lookdown generator to the unlabeled SIP generator:
$\mathcal{S}_k \widehat{\mathcal{L}}_k (f \circ \Phi_k) = (L_k f) \circ \Phi_k$ for all
$k \in \mathbb{N}$ when edge weights are symmetric. -/
theorem symmOp_lookdownGen_comp_phiConfig {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (α : V → ℝ) (k : ℕ) (f : Xi V k → ℝ) :
    symmOp V k (lookdownGen c α k (f ∘ phiConfig V k)) = (sipGen c α k f) ∘ phiConfig V k := by
  rw [symmOp_lookdownGen hc, symmOp_comp_phiConfig, symLabeledGen_comp_phiConfig]

/-- Intertwining relation $\mathfrak{a}_{k+1} L_k = L_{k+1} \mathfrak{a}_{k+1}$ between the
annihilation operator and the SIP generator for all $k \in \mathbb{N}$ when edge weights are
symmetric. -/
theorem annOp_sipGen {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (α : V → ℝ) (k : ℕ) (f : Xi V k → ℝ) :
    annOp V k (sipGen c α k f) = sipGen c α (k + 1) (annOp V k f) := by
  have hcomp : (annOp V k (sipGen c α k f)) ∘ phiConfig V (k + 1) =
      (sipGen c α (k + 1) (annOp V k f)) ∘ phiConfig V (k + 1) := by
    rw [annOp_comp_phiConfig, ← symLabeledGen_comp_phiConfig c α k,
      ← symmOp_comp_phiConfig k f, ← symmOp_lookdownGen hc, symmOp_topAnnOp_symmOp,
      topAnnOp_lookdownGen, symmOp_lookdownGen hc, symLabeledGen_eq_jumpGenerator,
      ← ProbabilityTheory.jumpGenerator_smul, ← symLabeledGen_eq_jumpGenerator,
      ← annOp_comp_phiConfig, symLabeledGen_comp_phiConfig]
  ext η; obtain ⟨x, rfl⟩ := phiConfig_surjective V (k + 1) η; exact congrFun hcomp x

/-- Iterated intertwining relation
$(\mathfrak{a}_{\ell + m} \circ \cdots \circ \mathfrak{a}_{\ell + 1}) L_\ell =
L_{\ell + m} (\mathfrak{a}_{\ell + m} \circ \cdots \circ \mathfrak{a}_{\ell + 1})$. -/
theorem annIter_sipGen {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (α : V → ℝ) (ℓ m : ℕ) (f : Xi V ℓ → ℝ) :
    annIter V ℓ m (sipGen c α ℓ f) = sipGen c α (ℓ + m) (annIter V ℓ m f) := by
  induction m with
  | zero => simp [annIter_zero_apply]
  | succ m ih =>
    rw [annIter_succ_apply, annIter_succ_apply, ih]; exact annOp_sipGen hc α (ℓ + m) _

end LabeledGeneratorsAndIntertwining

/-! ### 4. Invariant measure, non-reversibility, and time-reversal intertwining -/

section TimeReversal

private theorem toPMF_toMeasure_real_singleton_aux {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : ProbabilityTheory.IsProbDist p) (x : S) :
    hp.toPMF.toMeasure.real {x} = p x := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

private theorem prod_alpha_add_count {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ)
    {k : ℕ} (x : Fin k → V) (hα : ∀ v, 0 < α v) :
    (∏ i : Fin k, (α (x i) + ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = x i).card : ℝ))) =
      ∏ v : V, Real.Gamma (α v + phiConfig V k x v) / Real.Gamma (α v) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]; symm
    exact Finset.prod_eq_one fun v _ ↦ by simp [div_self (Real.Gamma_pos_of_pos (hα v)).ne']
  | succ k ih =>
    have hx : Fin.snoc (α := fun _ ↦ V) (x ∘ Fin.castSucc) (x (Fin.last k)) = x := by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
    set x' := x ∘ Fin.castSucc; set v₀ := x (Fin.last k); rw [Fin.prod_univ_castSucc]
    have hinit : (∏ i : Fin k, (α (x i.castSucc) + ((Finset.univ.filter fun j : Fin (k + 1) ↦
          j < i.castSucc ∧ x j = x i.castSucc).card : ℝ))) =
        ∏ i : Fin k,
          (α (x' i) + ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x' j = x' i).card : ℝ)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [card_filter_lt_castSucc x i (x i.castSucc)]; rfl
    rw [hinit, ih x', card_filter_lt_last x v₀]
    have hcnt : ((Finset.univ.filter fun j : Fin k ↦ x j.castSucc = v₀).card : ℝ) =
        phiConfig V k x' v₀ := by simp [phiConfig_apply, x']
    have hphi : phiConfig V (k + 1) x = addSite (phiConfig V k x') v₀ := by
      conv_lhs => rw [← hx, phiConfig_snoc]
    rw [hcnt, hphi, ← Finset.mul_prod_erase (Finset.univ : Finset V)
      (fun v ↦ Real.Gamma (α v + phiConfig V k x' v) / Real.Gamma (α v)) (Finset.mem_univ v₀),
      ← Finset.mul_prod_erase (Finset.univ : Finset V)
        (fun v ↦ Real.Gamma (α v + addSite (phiConfig V k x') v₀ v) / Real.Gamma (α v))
        (Finset.mem_univ v₀)]
    have hrest : (∏ v ∈ Finset.univ.erase v₀,
          Real.Gamma (α v + addSite (phiConfig V k x') v₀ v) / Real.Gamma (α v)) =
        ∏ v ∈ Finset.univ.erase v₀, Real.Gamma (α v + phiConfig V k x' v) / Real.Gamma (α v) :=
      Finset.prod_congr rfl fun v hv ↦ by rw [addSite_of_ne _ (Finset.ne_of_mem_erase hv)]
    have hv_pos : α v₀ + (phiConfig V k x' v₀ : ℝ) ≠ 0 := by have := hα v₀; positivity
    rw [hrest, addSite_self, Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hv_pos]
    ring

/-- Stationary distribution $\omega_k(\mathbf{x})$ of the symmetric and lookdown labeled
$\mathrm{SIP}_k(G, \alpha)$ models. -/
def omegaWeight {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ) (x : Fin k → V) : ℝ :=
  (∏ i : Fin k, (α (x i) + ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = x i).card : ℝ))) /
    ∏ i : Fin k, (alphaSum α + (i : ℝ))

/-- Definitional expansion of `omegaWeight`. -/
theorem omegaWeight_def {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ) :
    omegaWeight α k = fun x ↦
      (∏ i : Fin k, (α (x i) + ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = x i).card : ℝ))) /
        ∏ i : Fin k, (alphaSum α + (i : ℝ)) := by rfl

/-- Evaluation formula for `omegaWeight`. -/
@[simp, grind =]
theorem omegaWeight_apply {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ)
    (x : Fin k → V) :
    omegaWeight α k x =
      (∏ i : Fin k, (α (x i) + ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = x i).card : ℝ))) /
        ∏ i : Fin k, (alphaSum α + (i : ℝ)) := by rfl

/-- Strict positivity of `omegaWeight` when `V` is nonempty and site weights are positive. -/
theorem omegaWeight_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ v, 0 < α v) {k : ℕ} (x : Fin k → V) : 0 < omegaWeight α k x := by
  rw [omegaWeight_apply]; have hA := alphaSum_pos hα
  exact div_pos
    (Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg (hα (x i)) (Nat.cast_nonneg _))
    (Finset.prod_pos fun _ _ ↦ add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg _))

/-- Permutation invariance of `omegaWeight α k`: $\omega_k(\mathbf{x} \circ \sigma) =
\omega_k(\mathbf{x})$. -/
theorem omegaWeight_perm_invariant {V : Type*} [Fintype V] [DecidableEq V] {α : V → ℝ}
    (hα : ∀ v, 0 < α v) {k : ℕ} (x : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    omegaWeight α k (x ∘ σ) = omegaWeight α k x := by
  simp only [omegaWeight_apply, prod_alpha_add_count α _ hα, phiConfig_comp_perm]

/-- Recurrence for `omegaWeight` under appending a particle via `Fin.snoc`. -/
theorem omegaWeight_snoc {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ) {k : ℕ}
    (x : Fin k → V) (v : V) :
    omegaWeight α (k + 1) (Fin.snoc x v) = omegaWeight α k x *
      ((α v + ((Finset.univ.filter fun j : Fin k ↦ x j = v).card : ℝ)) /
        (alphaSum α + (k : ℝ))) := by
  set y : Fin (k + 1) → V := Fin.snoc (α := fun _ ↦ V) x v
  simp only [omegaWeight_apply]; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hy_last : y (Fin.last k) = v := by simp [y]
  have hinit : (∏ i : Fin k, (α (y i.castSucc) + ((Finset.univ.filter fun j : Fin (k + 1) ↦
        j < i.castSucc ∧ y j = y i.castSucc).card : ℝ))) =
      ∏ i : Fin k, (α (x i) + ((Finset.univ.filter fun j : Fin k ↦ j < i ∧ x j = x i).card : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [card_filter_lt_castSucc y i (y i.castSucc)]; simp [y]
  have hlast : (Finset.univ.filter fun j : Fin (k + 1) ↦ j < Fin.last k ∧ y j = v).card =
      (Finset.univ.filter fun j : Fin k ↦ x j = v).card := by
    rw [card_filter_lt_last y v]; simp [y]
  have hden :
      (∏ i : Fin k, (alphaSum α + (i.castSucc : ℝ))) = ∏ i : Fin k, (alphaSum α + (i : ℝ)) := rfl
  rw [hy_last, hinit, hlast, hden, Fin.val_last, div_mul_div_comm]

/-- Normalization identity $\sum_{\mathbf{x} \in V^k} \omega_k(\mathbf{x}) = 1$. -/
theorem sum_omegaWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ v, 0 < α v) (k : ℕ) : ∑ x : Fin k → V, omegaWeight α k x = 1 := by
  induction k with
  | zero =>
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → V)
      (fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [omegaWeight_apply]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 1) ↦ V), Fintype.sum_prod_type,
      Finset.sum_comm]
    have hA : alphaSum α + (k : ℝ) ≠ 0 := by have := alphaSum_pos hα; positivity
    have hinner (x : Fin k → V) :
        ∑ v : V, omegaWeight α (k + 1) (Fin.snocEquiv (fun _ ↦ V) (v, x)) = omegaWeight α k x := by
      simp_rw [Fin.snocEquiv_apply, omegaWeight_snoc, ← Finset.mul_sum, ← Finset.sum_div]
      have hsum : ∑ v : V, (α v + ((Finset.univ.filter fun j : Fin k ↦ x j = v).card : ℝ)) =
          alphaSum α + (k : ℝ) := by
        simp_rw [← phiConfig_apply (x := x)]
        rw [← alphaSum_apply (fun v ↦ α v + (phiConfig V k x v : ℝ)), alphaSum_add_nat]
      rw [hsum, div_self hA, mul_one]
    simp_rw [hinner]; exact ih

/-- `omegaWeight α k` is a finite probability distribution on `Fin k → V`. -/
theorem isProbDist_omegaWeight {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ v, 0 < α v) (k : ℕ) : ProbabilityTheory.IsProbDist (omegaWeight α k) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun x ↦ (omegaWeight_pos hα x).le, sum_omegaWeight_eq_one hα k⟩

/-- Detailed balance of `symLabeledRate c α k` with respect to `omegaWeight α k` when edge weights
are symmetric and site weights are positive. -/
theorem omegaWeight_symLabeledRate_detailed_balance {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v) {k : ℕ}
    (x y : Fin k → V) :
    omegaWeight α k x * symLabeledRate c α k x y =
      omegaWeight α k y * symLabeledRate c α k y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hex : ∃ (i : Fin k) (v : V), v ≠ x i ∧ y = Function.update x i v
    · obtain ⟨i, v, hv, rfl⟩ := hex
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
      set u := x i
      have hback_upd : Function.update (Function.update x i v) i u = x := by simp [u]
      have hur : symLabeledRate c α (m + 1) (Function.update x i v) x =
          c v u * (α u + ((Finset.univ.filter fun j : Fin (m + 1) ↦
            Function.update x i v j = u).card : ℝ)) := by
        conv_lhs => rw [← hback_upd]
        simpa using symLabeledRate_apply_update c α (Function.update x i v)
          (by simp [u, Ne.symm hv] : u ≠ Function.update x i v i)
      have hfl : symLabeledRate c α (m + 1) x (Function.update x i v) =
          c u v * (α v + ((Finset.univ.filter fun j : Fin (m + 1) ↦ x j = v).card : ℝ)) :=
        symLabeledRate_apply_update c α x hv
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
      set z : Fin m → V := (x ∘ σ) ∘ Fin.castSucc
      have hx_perm : x ∘ σ = Fin.snoc (α := fun _ ↦ V) z u := by
        ext j; exact Fin.lastCases (by simp [σ, u]) (fun _ ↦ by simp [z]) j
      have hy_perm : Function.update x i v ∘ σ = Fin.snoc (α := fun _ ↦ V) z v := by
        ext j; refine Fin.lastCases (by simp [σ]) (fun r ↦ ?_) j
        have hne : σ r.castSucc ≠ i := fun h ↦
          (Fin.castSucc_lt_last r).ne (σ.injective (by simpa [σ] using h))
        simp [z, Function.update_of_ne hne]
      have hcard_x : (Finset.univ.filter fun j : Fin (m + 1) ↦ x j = v).card =
          (Finset.univ.filter fun j : Fin m ↦ z j = v).card := by
        have h1 := congrArg (fun ξ : Xi V (m + 1) ↦ ξ v) (phiConfig_comp_perm x σ)
        rw [hx_perm, phiConfig_snoc, addSite_of_ne _ hv] at h1
        simpa only [phiConfig_apply] using h1.symm
      have hcard_y : (Finset.univ.filter fun j : Fin (m + 1) ↦ Function.update x i v j = u).card =
          (Finset.univ.filter fun j : Fin m ↦ z j = u).card := by
        have h1 := congrArg (fun ξ : Xi V (m + 1) ↦ ξ u)
          (phiConfig_comp_perm (Function.update x i v) σ)
        rw [hy_perm, phiConfig_snoc, addSite_of_ne _ (Ne.symm hv)] at h1
        simpa only [phiConfig_apply] using h1.symm
      have hωx : omegaWeight α (m + 1) x = omegaWeight α m z *
          ((α u + ((Finset.univ.filter fun j : Fin m ↦ z j = u).card : ℝ)) /
            (alphaSum α + (m : ℝ))) := by
        rw [← omegaWeight_perm_invariant hα x σ, hx_perm, omegaWeight_snoc]
      have hωy : omegaWeight α (m + 1) (Function.update x i v) = omegaWeight α m z *
          ((α v + ((Finset.univ.filter fun j : Fin m ↦ z j = v).card : ℝ)) /
            (alphaSum α + (m : ℝ))) := by
        rw [← omegaWeight_perm_invariant hα (Function.update x i v) σ, hy_perm, omegaWeight_snoc]
      rw [hfl, hur, hcard_x, hcard_y, hωx, hωy, hc u v]; ring
    · push Not at hex
      have hex' : ∀ (i : Fin k) (u : V), u ≠ y i → x ≠ Function.update y i u :=
        fun i u hu hxy_upd ↦ hex i (y i) (by rw [hxy_upd, Function.update_self]; exact Ne.symm hu)
          (by rw [hxy_upd]; ext j; by_cases hj : j = i <;> [simp [hj]; simp [hj]])
      have hr1 : symLabeledRate c α k x y = 0 :=
        symLabeledRate_eq_sum c α k x y ▸ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦
          ite_eq_right_iff.mpr fun h ↦ (hex i v h.1 h.2).elim
      have hr2 : symLabeledRate c α k y x = 0 :=
        symLabeledRate_eq_sum c α k y x ▸ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦
          ite_eq_right_iff.mpr fun h ↦ (hex' i u h.1 h.2).elim
      rw [hr1, hr2, mul_zero, mul_zero]

/-- Reversibility of `symLabeledRate c α k` with respect to the measure of `omegaWeight α k`. -/
theorem isJumpReversible_symLabeledRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} [MeasurableSpace (Fin k → V)] [MeasurableSingletonClass (Fin k → V)] {c : V → V → ℝ}
    {α : V → ℝ} (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v) :
    ProbabilityTheory.IsJumpReversible (isProbDist_omegaWeight hα k).toPMF.toMeasure
      (symLabeledRate c α k) := fun x y _ ↦ by
  simp only [toPMF_toMeasure_real_singleton_aux]
  exact omegaWeight_symLabeledRate_detailed_balance hc hα x y

/-- Jump invariance of `omegaWeight α k` for `symLabeledRate c α k`. -/
theorem isJumpInvariant_symLabeledRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} [MeasurableSpace (Fin k → V)] [MeasurableSingletonClass (Fin k → V)] {c : V → V → ℝ}
    {α : V → ℝ} (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v) :
    ProbabilityTheory.IsJumpInvariant (isProbDist_omegaWeight hα k).toPMF.toMeasure
      (symLabeledRate c α k) := (isJumpReversible_symLabeledRate hc hα).isJumpInvariant

private theorem sum_omegaWeight_mul_symmOp {V : Type*} [Fintype V] [DecidableEq V] {α : V → ℝ}
    (hα : ∀ v, 0 < α v) {k : ℕ} (φ ψ : (Fin k → V) → ℝ) :
    ∑ x : Fin k → V, omegaWeight α k x * (symmOp V k φ x * ψ x) =
      ∑ x : Fin k → V, omegaWeight α k x * (φ x * symmOp V k ψ x) := by
  simp_rw [symmOp_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦
    Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V)) _ _ fun x ↦ ?_
  have hcomp : (Equiv.arrowCongr σ.symm (Equiv.refl V)) x = x ∘ σ := rfl
  have hxσ : (x ∘ σ) ∘ ⇑(σ⁻¹) = x := by ext i; simp [Equiv.Perm.inv_def]
  rw [Equiv.inv_apply, hcomp, hxσ, omegaWeight_perm_invariant hα x σ]; ring

/-- Vanishing expectation $\sum_{\mathbf{x}} \omega_k(\mathbf{x})\, \widehat{\mathcal{L}}_k
\varphi(\mathbf{x}) = 0$ for the lookdown generator. -/
theorem sum_omegaWeight_mul_lookdownGen_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v)
    (k : ℕ) (φ : (Fin k → V) → ℝ) :
    ∑ x : Fin k → V, omegaWeight α k x * lookdownGen c α k φ x = 0 := by
  have hsym : ∑ x : Fin k → V, omegaWeight α k x * lookdownGen c α k φ x =
      ∑ x : Fin k → V, omegaWeight α k x * symmOp V k (lookdownGen c α k φ) x := by
    have h := (sum_omegaWeight_mul_symmOp hα (lookdownGen c α k φ) (fun _ ↦ 1)).symm
    rw [symmOp_const] at h; simpa only [mul_one] using h
  rw [hsym, symmOp_lookdownGen hc]; set ψ := symmOp V k φ
  have hsplit : ∑ x : Fin k → V, omegaWeight α k x * symLabeledGen c α k ψ x =
      (∑ x : Fin k → V, ∑ y : Fin k → V, omegaWeight α k x * symLabeledRate c α k x y * ψ y) -
      ∑ x : Fin k → V, ∑ y : Fin k → V, omegaWeight α k x * symLabeledRate c α k x y * ψ x := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [symLabeledGen_eq_jumpGenerator, ProbabilityTheory.jumpGenerator_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [omegaWeight_symLabeledRate_detailed_balance hc hα y x]

/-- Jump invariance of `omegaWeight α k` for the lookdown process `lookdownRate c α k`. -/
theorem isJumpInvariant_lookdownRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} [MeasurableSpace (Fin k → V)] [MeasurableSingletonClass (Fin k → V)] {c : V → V → ℝ}
    {α : V → ℝ} (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v) :
    ProbabilityTheory.IsJumpInvariant (isProbDist_omegaWeight hα k).toPMF.toMeasure
      (lookdownRate c α k) := by
  rw [ProbabilityTheory.isJumpInvariant_iff_sum]; intro φ
  simpa only [toPMF_toMeasure_real_singleton_aux, lookdownGen_eq_jumpGenerator] using
    sum_omegaWeight_mul_lookdownGen_eq_zero hc hα k φ

/-- Explicit finite witness (`V = Bool`, `k = 2`, unit weights) showing that `lookdownRate` fails
detailed balance with respect to `omegaWeight`. -/
theorem lookdown_not_reversible_counterexample :
    let c : Bool → Bool → ℝ := fun u v ↦ if u = v then 0 else 1
    let α : Bool → ℝ := fun _ ↦ 1
    let x : Fin 2 → Bool := ![true, false]
    let y : Fin 2 → Bool := ![false, false]
    omegaWeight α 2 x * lookdownRate c α 2 x y ≠ omegaWeight α 2 y * lookdownRate c α 2 y x := by
  intro c α x y
  have hr_xy : lookdownRate c α 2 x y = 1 := by
    rw [show y = Function.update x 0 false by decide,
      lookdownRate_apply_update c α x (by decide : false ≠ x 0),
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 0 ∧ x j = false).card = 0 by decide]
    simp [c, α, x]
  have hr_yx : lookdownRate c α 2 y x = 1 := by
    rw [show x = Function.update y 0 true by decide,
      lookdownRate_apply_update c α y (by decide : true ≠ y 0),
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 0 ∧ y j = true).card = 0 by decide]
    simp [c, α, y]
  have hA : alphaSum α = 2 := by simp only [alphaSum_apply, α, Fintype.sum_bool]; norm_num
  have hωx : omegaWeight α 2 x = 1 / 6 := by
    rw [omegaWeight_apply, Fin.prod_univ_two, Fin.prod_univ_two, hA,
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 0 ∧ x j = x 0).card = 0 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 1 ∧ x j = x 1).card = 0 by decide]
    simp only [α]; norm_num
  have hωy : omegaWeight α 2 y = 1 / 3 := by
    rw [omegaWeight_apply, Fin.prod_univ_two, Fin.prod_univ_two, hA,
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 0 ∧ y j = y 0).card = 0 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 1 ∧ y j = y 1).card = 1 by decide]
    simp only [α]; norm_num
  rw [hr_xy, hr_yx, hωx, hωy]; norm_num

/-- Time-reversal jump rates $\widehat{q}_k^*$ of the lookdown process with respect to
`omegaWeight α k`. -/
def lookdownRevRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (α : V → ℝ) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    (x y : Fin k → V) : ℝ :=
  ProbabilityTheory.adjointJumpRate (isProbDist_omegaWeight hα k).toPMF.toMeasure
    (lookdownRate c α k) x y

/-- Definitional expansion of `lookdownRevRate`. -/
theorem lookdownRevRate_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (α : V → ℝ) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)] :
    lookdownRevRate c α hα k =
      ProbabilityTheory.adjointJumpRate (isProbDist_omegaWeight hα k).toPMF.toMeasure
        (lookdownRate c α k) := by rfl

/-- Evaluation formula for `lookdownRevRate`. -/
@[simp, grind =]
theorem lookdownRevRate_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (α : V → ℝ) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    [MeasurableSingletonClass (Fin k → V)] (x y : Fin k → V) :
    lookdownRevRate c α hα k x y =
      if x = y then 0 else (omegaWeight α k y / omegaWeight α k x) * lookdownRate c α k y x := by
  rw [lookdownRevRate_def, ProbabilityTheory.adjointJumpRate_def]
  simp only [toPMF_toMeasure_real_singleton_aux, (omegaWeight_pos hα x).ne', or_false]

/-- Off-diagonal nonnegativity of `lookdownRevRate`. -/
theorem hasNonnegOffDiag_lookdownRevRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (hα : ∀ v, 0 < α v) (k : ℕ)
    [MeasurableSpace (Fin k → V)] :
    ProbabilityTheory.HasNonnegOffDiag (lookdownRevRate c α hα k) :=
  (hasNonnegOffDiag_lookdownRate k hc hα).adjointJumpRate _

/-- Infinitesimal generator $\widehat{\mathcal{L}}_k^*$ of the time-reversed lookdown process. -/
def lookdownRevGen {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (α : V → ℝ) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    (φ : (Fin k → V) → ℝ) (x : Fin k → V) : ℝ :=
  ProbabilityTheory.jumpGenerator (lookdownRevRate c α hα k) φ x

/-- Definitional expansion of `lookdownRevGen`. -/
theorem lookdownRevGen_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (α : V → ℝ) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    (φ : (Fin k → V) → ℝ) :
    lookdownRevGen c α hα k φ =
      fun x ↦ ProbabilityTheory.jumpGenerator (lookdownRevRate c α hα k) φ x := by rfl

/-- Pointwise evaluation formula for `lookdownRevGen`. -/
@[simp, grind =]
theorem lookdownRevGen_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (α : V → ℝ) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    (φ : (Fin k → V) → ℝ) (x : Fin k → V) :
    lookdownRevGen c α hα k φ x =
      ∑ y : Fin k → V, lookdownRevRate c α hα k x y * (φ y - φ x) := by rfl

private theorem integral_omegaWeight_eq_sum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    [MeasurableSingletonClass (Fin k → V)] (F : (Fin k → V) → ℝ) :
    ∫ x, F x ∂(isProbDist_omegaWeight hα k).toPMF.toMeasure =
      ∑ x : Fin k → V, omegaWeight α k x * F x := by
  simpa only [smul_eq_mul, toPMF_toMeasure_real_singleton_aux] using
    MeasureTheory.integral_fintype (μ := (isProbDist_omegaWeight hα k).toPMF.toMeasure)
      (f := F) MeasureTheory.Integrable.of_finite

private theorem eq_of_sum_omegaWeight_mul_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ v, 0 < α v) {k : ℕ} {f g : (Fin k → V) → ℝ}
    (h : ∀ u : (Fin k → V) → ℝ, ∑ x : Fin k → V, omegaWeight α k x * (u x * f x) =
      ∑ x : Fin k → V, omegaWeight α k x * (u x * g x)) : f = g := by
  ext x₀; have h0 := h (fun x ↦ if x = x₀ then 1 else 0)
  have hsimp (w : (Fin k → V) → ℝ) :
      (∑ x : Fin k → V, omegaWeight α k x * ((if x = x₀ then 1 else 0) * w x)) =
        omegaWeight α k x₀ * w x₀ := by
    rw [Finset.sum_eq_single x₀ (fun _ _ hx ↦ by simp [hx])
      (fun hc ↦ (hc (Finset.mem_univ _)).elim)]; simp
  rw [hsimp f, hsimp g] at h0; exact mul_left_cancel₀ (omegaWeight_pos hα x₀).ne' h0

private theorem sum_omegaWeight_mul_lookdownGen_eq_rev {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {c : V → V → ℝ} {α : V → ℝ} (hc_nonneg : ∀ u v, 0 ≤ c u v)
    (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    [MeasurableSingletonClass (Fin k → V)] (u v : (Fin k → V) → ℝ) :
    ∑ x : Fin k → V, omegaWeight α k x * (u x * lookdownGen c α k v x) =
      ∑ x : Fin k → V, omegaWeight α k x * (lookdownRevGen c α hα k u x * v x) := by
  have hadj := ProbabilityTheory.integral_mul_jumpGenerator_eq_adjoint
    (hasNonnegOffDiag_lookdownRate k hc_nonneg hα) (isJumpInvariant_lookdownRate hc hα) u v
  rwa [integral_omegaWeight_eq_sum hα k, integral_omegaWeight_eq_sum hα k] at hadj

/-- Symmetrization intertwines the forward and time-reversed lookdown generators:
$\mathcal{S}_k \widehat{\mathcal{L}}_k = \widehat{\mathcal{L}}_k^* \mathcal{S}_k$ when edge weights
are nonnegative and symmetric and site weights are positive. -/
theorem symmOp_lookdownGen_eq_lookdownRevGen_symmOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {c : V → V → ℝ} {α : V → ℝ} (hc_nonneg : ∀ u v, 0 ≤ c u v)
    (hc : ∀ u v, c u v = c v u) (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)]
    [MeasurableSingletonClass (Fin k → V)] (φ : (Fin k → V) → ℝ) :
    symmOp V k (lookdownGen c α k φ) = lookdownRevGen c α hα k (symmOp V k φ) := by
  refine eq_of_sum_omegaWeight_mul_eq hα fun ψ ↦ ?_
  have hrev_sym := (isJumpReversible_symLabeledRate (k := k) hc hα).integral_mul_jumpGenerator_comm
    (symmOp V k ψ) (symmOp V k φ)
  rw [integral_omegaWeight_eq_sum hα k, integral_omegaWeight_eq_sum hα k] at hrev_sym
  calc ∑ x : Fin k → V, omegaWeight α k x * (ψ x * symmOp V k (lookdownGen c α k φ) x)
      = ∑ x : Fin k → V, omegaWeight α k x * (ψ x * symLabeledGen c α k (symmOp V k φ) x) := by
        rw [symmOp_lookdownGen hc]
    _ = ∑ x : Fin k → V, omegaWeight α k x *
          (symmOp V k ψ x * symLabeledGen c α k (symmOp V k φ) x) := by
        have h1 := sum_omegaWeight_mul_symmOp hα (symLabeledGen c α k (symmOp V k φ)) ψ
        rw [symmOp_symLabeledGen, symmOp_idem] at h1
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
          (h1.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))
    _ = ∑ x : Fin k → V, omegaWeight α k x *
          (symLabeledGen c α k (symmOp V k ψ) x * symmOp V k φ x) := hrev_sym
    _ = ∑ x : Fin k → V, omegaWeight α k x * (lookdownGen c α k ψ x * symmOp V k φ x) := by
        rw [← symmOp_lookdownGen hc, sum_omegaWeight_mul_symmOp hα, symmOp_idem]
    _ = ∑ x : Fin k → V, omegaWeight α k x *
          (ψ x * lookdownRevGen c α hα k (symmOp V k φ) x) := by
        have hadj := sum_omegaWeight_mul_lookdownGen_eq_rev hc_nonneg hc hα k (symmOp V k φ) ψ
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
          (hadj.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Labeled top-particle creation operator $\mathcal{C}_k : \mathbb{R}^{V^{k+1}} \to
\mathbb{R}^{V^k}$ mapping $\psi$ to $\mathbf{x} \mapsto \sum_{v \in V}
(\alpha_v + \#\{j : x_j = v\})\, \psi(\mathrm{snoc}(\mathbf{x}, v))$. -/
def topCreOp (V : Type*) [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ) :
    ((Fin (k + 1) → V) → ℝ) →ₗ[ℝ] ((Fin k → V) → ℝ) where
  toFun ψ x := ∑ v : V,
    (α v + ((Finset.univ.filter fun j : Fin k ↦ x j = v).card : ℝ)) * ψ (Fin.snoc x v)
  map_add' _ _ := by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional expansion of `topCreOp`. -/
theorem topCreOp_def (V : Type*) [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ) :
    (topCreOp V α k : ((Fin (k + 1) → V) → ℝ) → ((Fin k → V) → ℝ)) = fun ψ x ↦ ∑ v : V,
      (α v + ((Finset.univ.filter fun j : Fin k ↦ x j = v).card : ℝ)) * ψ (Fin.snoc x v) := by rfl

/-- Evaluation formula for `topCreOp`. -/
@[simp, grind =]
theorem topCreOp_apply {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ)
    (ψ : (Fin (k + 1) → V) → ℝ) (x : Fin k → V) :
    topCreOp V α k ψ x = ∑ v : V,
      (α v + ((Finset.univ.filter fun j : Fin k ↦ x j = v).card : ℝ)) * ψ (Fin.snoc x v) := by rfl

private theorem sum_omegaWeight_mul_topAnnOp_eq_topCreOp {V : Type*} [Fintype V] [DecidableEq V]
    (α : V → ℝ) (k : ℕ) (φ : (Fin k → V) → ℝ) (ψ : (Fin (k + 1) → V) → ℝ) :
    ∑ y : Fin (k + 1) → V, omegaWeight α (k + 1) y * (topAnnOp V k φ y * ψ y) =
      (alphaSum α + (k : ℝ))⁻¹ *
        ∑ x : Fin k → V, omegaWeight α k x * (φ x * topCreOp V α k ψ x) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 1) ↦ V), Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Fin.snocEquiv_apply, omegaWeight_snoc, topAnnOp_apply, topCreOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcast : Fin.snoc (α := fun _ ↦ V) x v ∘ Fin.castSucc = x := by ext i; simp
  rw [hcast, div_eq_mul_inv]; ring

/-- Intertwining relation $\mathcal{C}_k \widehat{\mathcal{L}}_{k+1}^* =
\widehat{\mathcal{L}}_k^* \mathcal{C}_k$ between the time-reversed lookdown generator and the
labeled creation operator. -/
theorem topCreOp_lookdownRevGen {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_nonneg : ∀ u v, 0 ≤ c u v) (hc : ∀ u v, c u v = c v u)
    (hα : ∀ v, 0 < α v) (k : ℕ) [MeasurableSpace (Fin k → V)] [MeasurableSingletonClass (Fin k → V)]
    [MeasurableSpace (Fin (k + 1) → V)] [MeasurableSingletonClass (Fin (k + 1) → V)]
    (ψ : (Fin (k + 1) → V) → ℝ) :
    topCreOp V α k (lookdownRevGen c α hα (k + 1) ψ) =
      lookdownRevGen c α hα k (topCreOp V α k ψ) := by
  have hA : (alphaSum α + (k : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by have := alphaSum_pos hα; positivity)
  refine eq_of_sum_omegaWeight_mul_eq hα fun φ ↦ mul_left_cancel₀ hA ?_
  calc (alphaSum α + (k : ℝ))⁻¹ * ∑ x : Fin k → V,
        omegaWeight α k x * (φ x * topCreOp V α k (lookdownRevGen c α hα (k + 1) ψ) x)
      = ∑ y : Fin (k + 1) → V, omegaWeight α (k + 1) y *
          (topAnnOp V k φ y * lookdownRevGen c α hα (k + 1) ψ y) :=
        (sum_omegaWeight_mul_topAnnOp_eq_topCreOp α k φ _).symm
    _ = ∑ y : Fin (k + 1) → V, omegaWeight α (k + 1) y *
          (lookdownGen c α (k + 1) (topAnnOp V k φ) y * ψ y) := by
        have hadj := sum_omegaWeight_mul_lookdownGen_eq_rev hc_nonneg hc hα (k + 1) ψ
          (topAnnOp V k φ)
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
          (hadj.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))
    _ = (alphaSum α + (k : ℝ))⁻¹ *
          ∑ x : Fin k → V, omegaWeight α k x * (lookdownGen c α k φ x * topCreOp V α k ψ x) := by
        rw [← topAnnOp_lookdownGen]; exact sum_omegaWeight_mul_topAnnOp_eq_topCreOp α k _ ψ
    _ = (alphaSum α + (k : ℝ))⁻¹ * ∑ x : Fin k → V,
          omegaWeight α k x * (φ x * lookdownRevGen c α hα k (topCreOp V α k ψ) x) := by
        congr 1
        have hadj := sum_omegaWeight_mul_lookdownGen_eq_rev hc_nonneg hc hα k (topCreOp V α k ψ) φ
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
          (hadj.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))

end TimeReversal

end Papers.arxiv_2303_16607

end
