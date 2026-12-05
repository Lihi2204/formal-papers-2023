module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh,
   "Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
   Inclusions", arXiv:2302.04099 (v2), https://arxiv.org/abs/2302.04099v2. Original paper
   copyright (c) 2023 Quoc Tran-Dinh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

/-!
# Extra-Anchored Gradient (EAG) Method for Co-Hypomonotone Inclusions

Formalization of the Extra-Anchored Gradient (EAG) method for solving co-hypomonotone
operator inclusions $0 \in (F + T)(x^\star)$ on an arbitrary real inner product space $H$, where
$F : H \to H$ is $L$-Lipschitz continuous, $T : H \to \mathcal{P}(H)$ is a set-valued operator,
and $F + T$ is $\rho$-co-hypomonotone.

## Main declarations

- **Parameters & residual quantities**: `Papers.arxiv_2302_04099.eagTau`,
  `Papers.arxiv_2302_04099.eagTau_def`, `Papers.arxiv_2302_04099.eagTau_apply`,
  `Papers.arxiv_2302_04099.eagTau_pos`, `Papers.arxiv_2302_04099.eagTau_lt_one`,
  `Papers.arxiv_2302_04099.one_sub_eagTau`, `Papers.arxiv_2302_04099.one_sub_eagTau_pos`,
  `Papers.arxiv_2302_04099.eagEtaHat`, `Papers.arxiv_2302_04099.eagEtaHat_def`,
  `Papers.arxiv_2302_04099.eagEtaHat_apply`, `Papers.arxiv_2302_04099.eagW`,
  `Papers.arxiv_2302_04099.eagW_def`, `Papers.arxiv_2302_04099.eagW_apply`,
  `Papers.arxiv_2302_04099.eagWHat`, `Papers.arxiv_2302_04099.eagWHat_def`,
  `Papers.arxiv_2302_04099.eagWHat_apply`.
- **EAG sequence specification, resolvent equivalence & generator**:
  `Papers.arxiv_2302_04099.IsEAGSeq`, `Papers.arxiv_2302_04099.isEAGSeq_iff`,
  `Papers.arxiv_2302_04099.IsEAGSeq.w_mem`,
  `Papers.arxiv_2302_04099.isEAGSeq_iff_mem_setResolvent`,
  `Papers.arxiv_2302_04099.isEAGSeq_iff_hasSingleValuedResolvent`,
  `Papers.arxiv_2302_04099.eagIter`, `Papers.arxiv_2302_04099.eagIter_def`,
  `Papers.arxiv_2302_04099.eagIter_zero`, `Papers.arxiv_2302_04099.eagIter_succ`,
  `Papers.arxiv_2302_04099.isEAGSeq_eagIter`.
- **Lyapunov potential & descent**: `Papers.arxiv_2302_04099.eagPotential`,
  `Papers.arxiv_2302_04099.eagPotential_def`,
  `Papers.arxiv_2302_04099.eagPotential_apply`, `Papers.arxiv_2302_04099.eagA`,
  `Papers.arxiv_2302_04099.eagA_def`, `Papers.arxiv_2302_04099.eagA_apply`,
  `Papers.arxiv_2302_04099.eagA_zero`, `Papers.arxiv_2302_04099.eagA_pos`,
  `Papers.arxiv_2302_04099.eagB`, `Papers.arxiv_2302_04099.eagB_def`,
  `Papers.arxiv_2302_04099.eagB_apply`, `Papers.arxiv_2302_04099.eagB_zero`,
  `Papers.arxiv_2302_04099.eagB_pos`, `Papers.arxiv_2302_04099.eagPotential_zero_eq`,
  `Papers.arxiv_2302_04099.eagPotential_sub_succ_ge`,
  `Papers.arxiv_2302_04099.eagPotential_succ_le`,
  `Papers.arxiv_2302_04099.eagPotential_le_zero`,
  `Papers.arxiv_2302_04099.eagPotential_lower_bound`.
- **Convergence rates & witness**: `Papers.arxiv_2302_04099.eag_convergence`,
  `Papers.arxiv_2302_04099.eag_convergence_of_le_inv`,
  `Papers.arxiv_2302_04099.eag_convergence_fbResidual`,
  `Papers.arxiv_2302_04099.eag_convergence_fbResidual_of_le_inv`,
  `Papers.arxiv_2302_04099.exists_nontrivial_eag_convergence_witness`.

## Source correspondence

Anchored to Section 5.1 of
`main.tex` (arXiv:2302.04099v2):
- `\eqref{eq:EAG}`, `\eqref{eq:EAG_ex2}`, `\eqref{eq:EAG_ex3}`: `IsEAGSeq`, `eagW`, `eagWHat`,
  `IsEAGSeq.w_mem`.
- `\eqref{eq:EAG_impl}`: `isEAGSeq_iff_mem_setResolvent`,
  `isEAGSeq_iff_hasSingleValuedResolvent`, `eagIter`, `isEAGSeq_eagIter`.
- `\eqref{eq:EAG_param_update}`: `eagTau`, `eagEtaHat`.
- `\eqref{eq:EAG_potential_func}`: `eagPotential`, `eagA`, `eagB`.
- `\eqref{eq:EAG_proof1}`–`\eqref{eq:EAG_proof3_b}`: `eagPotential_sub_succ_ge`,
  `eagPotential_succ_le`, `eagPotential_le_zero`, `eagPotential_lower_bound`.
- `\label{th:cEAG_convergence}`, `\eqref{eq:EAG_convergence1}`, `\eqref{eq:EAG_convergence1b}`:
  `eag_convergence`, `eag_convergence_of_le_inv`, `eag_convergence_fbResidual`,
  `eag_convergence_fbResidual_of_le_inv`.
- Intended-domain non-vacuity: `exists_nontrivial_eag_convergence_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04099

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### EAG Parameters and Residual Sequences -/

section Parameters

/-- Anchor weight sequence $\tau_k = \frac{1}{k + 2}$ for the EAG method. -/
noncomputable def eagTau (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagTau`. -/
theorem eagTau_def : eagTau = fun k : ℕ ↦ 1 / ((k : ℝ) + 2) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagTau`. -/
@[simp, grind =]
theorem eagTau_apply (k : ℕ) : eagTau k = 1 / ((k : ℝ) + 2) := by rfl

/-- Positivity of the anchor weight `eagTau k`. -/
theorem eagTau_pos (k : ℕ) : 0 < eagTau k := by
  rw [eagTau_apply]
  positivity

/-- Strict upper bound `eagTau k < 1`. -/
theorem eagTau_lt_one (k : ℕ) : eagTau k < 1 := by
  rw [eagTau_apply, div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Closed form for `1 - eagTau k`. -/
theorem one_sub_eagTau (k : ℕ) : 1 - eagTau k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  rw [eagTau_apply]
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk]
  ring

/-- Positivity of `1 - eagTau k`. -/
theorem one_sub_eagTau_pos (k : ℕ) : 0 < 1 - eagTau k :=
  sub_pos.mpr (eagTau_lt_one k)

/-- Step-size parameter sequence $\hat{\eta}_k = (1 - \tau_k) \eta$ for the EAG method. -/
noncomputable def eagEtaHat (η : ℝ) (k : ℕ) : ℝ := (1 - eagTau k) * η

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagEtaHat`. -/
theorem eagEtaHat_def (η : ℝ) : eagEtaHat η = fun k ↦ (1 - eagTau k) * η := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagEtaHat`. -/
@[simp, grind =]
theorem eagEtaHat_apply (η : ℝ) (k : ℕ) : eagEtaHat η k = (1 - eagTau k) * η := by rfl

end Parameters

section ResidualDefs

variable {H : Type*} [Add H]

/-- Inclusion residual $w^k = F(x^k) + \xi^k$ along an EAG trajectory. -/
def eagW (F : H → H) (x ξ : ℕ → H) (k : ℕ) : H := F (x k) + ξ k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagW`. -/
theorem eagW_def (F : H → H) (x ξ : ℕ → H) : eagW F x ξ = fun k ↦ F (x k) + ξ k := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagW`. -/
@[simp, grind =]
theorem eagW_apply (F : H → H) (x ξ : ℕ → H) (k : ℕ) : eagW F x ξ k = F (x k) + ξ k := by rfl

/-- Extrapolated inclusion vector $\hat{w}^{k+1} = F(y^k) + \xi^{k+1}$ indexed by `k`. -/
def eagWHat (F : H → H) (y ξ : ℕ → H) (k : ℕ) : H := F (y k) + ξ (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagWHat`. -/
theorem eagWHat_def (F : H → H) (y ξ : ℕ → H) :
    eagWHat F y ξ = fun k ↦ F (y k) + ξ (k + 1) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagWHat`. -/
@[simp, grind =]
theorem eagWHat_apply (F : H → H) (y ξ : ℕ → H) (k : ℕ) :
    eagWHat F y ξ k = F (y k) + ξ (k + 1) := by rfl

end ResidualDefs

/-! ### EAG Iterate Specification, Resolvent Equivalence, and Explicit Generator -/

section SequenceSpec

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Purely propositional specification of an Extra-Anchored Gradient (EAG) sequence `(x, y, ξ)`
for `F + T` with co-hypomonotonicity parameter `ρ`, step size `η`, anchor weights `τ`, and
extrapolation steps `ηHat`. -/
structure IsEAGSeq (F : H → H) (T : H → Set H) (ρ η : ℝ) (τ ηHat : ℕ → ℝ)
    (x y ξ : ℕ → H) : Prop where
  /-- Selection witness $\xi^k \in T(x^k)$ at every iterate. -/
  xi_mem : ∀ k, ξ k ∈ T (x k)
  /-- Extrapolation update $y^k = x^k + \tau_k(x^0 - x^k) - (\hat{\eta}_k - 2\rho(1-\tau_k))w^k$.
  -/
  y_eq : ∀ k, y k = x k + τ k • (x 0 - x k) - (ηHat k - 2 * ρ * (1 - τ k)) • (F (x k) + ξ k)
  /-- Next-iterate update
  $x^{k+1} = x^k + \tau_k(x^0 - x^k) - \eta(F(y^k) + \xi^{k+1}) + 2\rho(1-\tau_k)w^k$. -/
  x_succ : ∀ k, x (k + 1) =
    x k + τ k • (x 0 - x k) - η • (F (y k) + ξ (k + 1)) +
      (2 * ρ * (1 - τ k)) • (F (x k) + ξ k)

/-- Unfolding characterization of `Papers.arxiv_2302_04099.IsEAGSeq`. -/
theorem isEAGSeq_iff {F : H → H} {T : H → Set H} {ρ η : ℝ} {τ ηHat : ℕ → ℝ}
    {x y ξ : ℕ → H} :
    IsEAGSeq F T ρ η τ ηHat x y ξ ↔
      (∀ k, ξ k ∈ T (x k)) ∧
      (∀ k, y k = x k + τ k • (x 0 - x k) - (ηHat k - 2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) ∧
      (∀ k, x (k + 1) = x k + τ k • (x 0 - x k) - η • (F (y k) + ξ (k + 1)) +
        (2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) :=
  ⟨fun h ↦ ⟨h.xi_mem, h.y_eq, h.x_succ⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every residual $w^k = F(x^k) + \xi^k$ of an EAG sequence lies in $(F + T)(x^k)$. -/
theorem IsEAGSeq.w_mem {F : H → H} {T : H → Set H} {ρ η : ℝ} {τ ηHat : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsEAGSeq F T ρ η τ ηHat x y ξ) (k : ℕ) :
    eagW F x ξ k ∈ opAdd (ofFun F) T (x k) := by
  exact mem_opAdd_iff.mpr ⟨F (x k), mem_ofFun_iff.mpr rfl, ξ k, hseq.xi_mem k, rfl⟩

/-- Equivalence between the implicit EAG specification `IsEAGSeq` and the set-valued resolvent
implementation for $\eta \ne 0$. -/
theorem isEAGSeq_iff_mem_setResolvent {F : H → H} {T : H → Set H} {ρ η : ℝ} (hη : η ≠ 0)
    {τ ηHat : ℕ → ℝ} {x y ξ : ℕ → H} :
    IsEAGSeq F T ρ η τ ηHat x y ξ ↔
      ξ 0 ∈ T (x 0) ∧
      (∀ k, y k = x k + τ k • (x 0 - x k) - (ηHat k - 2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) ∧
      (∀ k, x (k + 1) ∈ setResolvent T η (y k - η • F (y k) + ηHat k • (F (x k) + ξ k))) ∧
      (∀ k, ξ (k + 1) = η⁻¹ • (y k - x (k + 1) - η • F (y k) + ηHat k • (F (x k) + ξ k))) := by
  constructor
  · intro hseq
    refine ⟨hseq.xi_mem 0, hseq.y_eq, ?_, ?_⟩
    · intro k
      rw [mem_setResolvent_iff]
      refine ⟨ξ (k + 1), hseq.xi_mem (k + 1), ?_⟩
      have hx := hseq.x_succ k
      have hy := hseq.y_eq k
      rw [smul_add] at hx
      rw [sub_smul] at hy
      calc x (k + 1) + η • ξ (k + 1)
          = x k + τ k • (x 0 - x k) - η • F (y k) +
              (2 * ρ * (1 - τ k)) • (F (x k) + ξ k) := by
            rw [hx]; abel
        _ = y k - η • F (y k) + ηHat k • (F (x k) + ξ k) := by
            rw [hy]; abel
    · intro k
      have hx := hseq.x_succ k
      have hy := hseq.y_eq k
      rw [smul_add] at hx
      rw [sub_smul] at hy
      have hdiff : y k - x (k + 1) - η • F (y k) + ηHat k • (F (x k) + ξ k) = η • ξ (k + 1) := by
        rw [hx, hy]; abel
      rw [hdiff, inv_smul_smul₀ hη]
  · rintro ⟨hξ₀, hy, hres, hξ_succ⟩
    refine ⟨?_, hy, ?_⟩
    · intro k
      cases k with
      | zero => exact hξ₀
      | succ k =>
        have hmem := (mem_setResolvent_iff_mem hη).mp (hres k)
        have hrew : η⁻¹ • ((y k - η • F (y k) + ηHat k • (F (x k) + ξ k)) - x (k + 1)) =
            ξ (k + 1) := by
          rw [hξ_succ k]
          congr 1
          abel
        rwa [hrew] at hmem
    · intro k
      have hsmul : η • ξ (k + 1) = y k - x (k + 1) - η • F (y k) + ηHat k • (F (x k) + ξ k) := by
        rw [hξ_succ k, smul_inv_smul₀ hη]
      have hyk := hy k
      rw [sub_smul] at hyk
      rw [smul_add]
      calc x (k + 1) = (y k - η • F (y k) + ηHat k • (F (x k) + ξ k)) - η • ξ (k + 1) := by
            rw [hsmul]; abel
        _ = x k + τ k • (x 0 - x k) - (η • F (y k) + η • ξ (k + 1)) +
              (2 * ρ * (1 - τ k)) • (F (x k) + ξ k) := by
            rw [hyk]; abel

/-- Characterization of `IsEAGSeq` when $T$ has a single-valued resolvent `J` at step $\eta \ne 0$.
-/
theorem isEAGSeq_iff_hasSingleValuedResolvent {F J : H → H} {T : H → Set H} {ρ η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) {τ ηHat : ℕ → ℝ} {x y ξ : ℕ → H} :
    IsEAGSeq F T ρ η τ ηHat x y ξ ↔
      ξ 0 ∈ T (x 0) ∧
      (∀ k, y k = x k + τ k • (x 0 - x k) - (ηHat k - 2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) ∧
      (∀ k, x (k + 1) = J (y k - η • F (y k) + ηHat k • (F (x k) + ξ k))) ∧
      (∀ k, ξ (k + 1) = η⁻¹ • (y k - x (k + 1) - η • F (y k) + ηHat k • (F (x k) + ξ k))) := by
  rw [isEAGSeq_iff_mem_setResolvent hη]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun k ↦ ?_
  rw [hJ _, Set.mem_singleton_iff]

/-- Explicit EAG sequence generator `(x k, y k, ξ k)` using a resolvent map `J : H → H` and
initial state `(x₀, ξ₀)`. -/
noncomputable def eagIter (F J : H → H) (ρ η : ℝ) (τ ηHat : ℕ → ℝ) (x₀ ξ₀ : H) :
    ℕ → H × H × H
  | 0 =>
    (x₀, x₀ + τ 0 • (x₀ - x₀) - (ηHat 0 - 2 * ρ * (1 - τ 0)) • (F x₀ + ξ₀), ξ₀)
  | k + 1 =>
    let cur := eagIter F J ρ η τ ηHat x₀ ξ₀ k
    let xk := cur.1
    let yk := cur.2.1
    let xik := cur.2.2
    let xNext := J (yk - η • F yk + ηHat k • (F xk + xik))
    let xiNext := η⁻¹ • (yk - xNext - η • F yk + ηHat k • (F xk + xik))
    let yNext := xNext + τ (k + 1) • (x₀ - xNext) -
      (ηHat (k + 1) - 2 * ρ * (1 - τ (k + 1))) • (F xNext + xiNext)
    (xNext, yNext, xiNext)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagIter`. -/
theorem eagIter_def (F J : H → H) (ρ η : ℝ) (τ ηHat : ℕ → ℝ) (x₀ ξ₀ : H) :
    ∀ k : ℕ, eagIter F J ρ η τ ηHat x₀ ξ₀ k =
      match k with
      | 0 => (x₀, x₀ + τ 0 • (x₀ - x₀) - (ηHat 0 - 2 * ρ * (1 - τ 0)) • (F x₀ + ξ₀), ξ₀)
      | m + 1 =>
        let cur := eagIter F J ρ η τ ηHat x₀ ξ₀ m
        let xNext := J (cur.2.1 - η • F cur.2.1 + ηHat m • (F cur.1 + cur.2.2))
        let xiNext := η⁻¹ • (cur.2.1 - xNext - η • F cur.2.1 + ηHat m • (F cur.1 + cur.2.2))
        let yNext := xNext + τ (m + 1) • (x₀ - xNext) -
          (ηHat (m + 1) - 2 * ρ * (1 - τ (m + 1))) • (F xNext + xiNext)
        (xNext, yNext, xiNext) := by
  intro k
  cases k <;> rfl

/-- Initial iterate formula for `Papers.arxiv_2302_04099.eagIter`. -/
@[simp, grind =]
theorem eagIter_zero (F J : H → H) (ρ η : ℝ) (τ ηHat : ℕ → ℝ) (x₀ ξ₀ : H) :
    eagIter F J ρ η τ ηHat x₀ ξ₀ 0 =
      (x₀, x₀ + τ 0 • (x₀ - x₀) - (ηHat 0 - 2 * ρ * (1 - τ 0)) • (F x₀ + ξ₀), ξ₀) := by rfl

/-- Recursive step formula for `Papers.arxiv_2302_04099.eagIter`. -/
@[simp, grind =]
theorem eagIter_succ (F J : H → H) (ρ η : ℝ) (τ ηHat : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) :
    eagIter F J ρ η τ ηHat x₀ ξ₀ (k + 1) =
      let cur := eagIter F J ρ η τ ηHat x₀ ξ₀ k
      let xNext := J (cur.2.1 - η • F cur.2.1 + ηHat k • (F cur.1 + cur.2.2))
      let xiNext := η⁻¹ • (cur.2.1 - xNext - η • F cur.2.1 + ηHat k • (F cur.1 + cur.2.2))
      let yNext := xNext + τ (k + 1) • (x₀ - xNext) -
        (ηHat (k + 1) - 2 * ρ * (1 - τ (k + 1))) • (F xNext + xiNext)
      (xNext, yNext, xiNext) := by rfl

/-- Whenever `J` selects from `setResolvent T η`, $\eta \ne 0$, and $\xi_0 \in T(x_0)$, the
explicit sequence `eagIter` satisfies `IsEAGSeq` (with initial values `x₀` and `ξ₀`). -/
theorem isEAGSeq_eagIter {F J : H → H} {T : H → Set H} {ρ η : ℝ} {τ ηHat : ℕ → ℝ}
    {x₀ ξ₀ : H} (hJ : ∀ u, J u ∈ setResolvent T η u) (hη : η ≠ 0) (hξ₀ : ξ₀ ∈ T x₀) :
    IsEAGSeq F T ρ η τ ηHat
      (fun k ↦ (eagIter F J ρ η τ ηHat x₀ ξ₀ k).1)
      (fun k ↦ (eagIter F J ρ η τ ηHat x₀ ξ₀ k).2.1)
      (fun k ↦ (eagIter F J ρ η τ ηHat x₀ ξ₀ k).2.2) := by
  rw [isEAGSeq_iff_mem_setResolvent hη]
  refine ⟨hξ₀, fun k ↦ ?_, fun k ↦ hJ _, fun k ↦ rfl⟩
  cases k <;> rfl

end SequenceSpec

/-! ### EAG Lyapunov Function and One-Step Descent -/

section PotentialDefs

/-- Quadratic Lyapunov weight $a_k = \frac{b_0[(\eta - 2\rho)(k+1) + 2\rho](k+1)}{2}$. -/
noncomputable def eagA (η ρ b₀ : ℝ) (k : ℕ) : ℝ :=
  b₀ * ((η - 2 * ρ) * ((k : ℝ) + 1) + 2 * ρ) * ((k : ℝ) + 1) / 2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagA`. -/
theorem eagA_def (η ρ b₀ : ℝ) :
    eagA η ρ b₀ =
      fun k : ℕ ↦ b₀ * ((η - 2 * ρ) * ((k : ℝ) + 1) + 2 * ρ) * ((k : ℝ) + 1) / 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagA`. -/
@[simp, grind =]
theorem eagA_apply (η ρ b₀ : ℝ) (k : ℕ) :
    eagA η ρ b₀ k = b₀ * ((η - 2 * ρ) * ((k : ℝ) + 1) + 2 * ρ) * ((k : ℝ) + 1) / 2 := by rfl

/-- Initial value `eagA η ρ b₀ 0 = b₀ * η / 2`. -/
theorem eagA_zero (η ρ b₀ : ℝ) : eagA η ρ b₀ 0 = b₀ * η / 2 := by
  rw [eagA_apply]
  ring

/-- Positivity of `eagA η ρ b₀ k` when `0 < b₀`, `0 < η`, and `2 * ρ < η`. -/
theorem eagA_pos {η ρ b₀ : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η) (hη_gt : 2 * ρ < η) (k : ℕ) :
    0 < eagA η ρ b₀ k := by
  rw [eagA_apply]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlin : 0 < (η - 2 * ρ) * ((k : ℝ) + 1) + 2 * ρ := by
    by_cases hρ : 0 ≤ ρ
    · have h1 : 0 < (η - 2 * ρ) * ((k : ℝ) + 1) := mul_pos (sub_pos.mpr hη_gt) (by positivity)
      linarith
    · have hrew : (η - 2 * ρ) * ((k : ℝ) + 1) + 2 * ρ = η * ((k : ℝ) + 1) + (-2 * ρ) * (k : ℝ) :=
        by ring
      rw [hrew]
      have h1 : 0 < η * ((k : ℝ) + 1) := mul_pos hη (by positivity)
      have h2 : 0 ≤ (-2 * ρ) * (k : ℝ) := mul_nonneg (by linarith) hk_nn
      linarith
  positivity

/-- Linear Lyapunov weight $b_k = b_0 (k + 1)$. -/
noncomputable def eagB (b₀ : ℝ) (k : ℕ) : ℝ := b₀ * ((k : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagB`. -/
theorem eagB_def (b₀ : ℝ) : eagB b₀ = fun k : ℕ ↦ b₀ * ((k : ℝ) + 1) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagB`. -/
@[simp, grind =]
theorem eagB_apply (b₀ : ℝ) (k : ℕ) : eagB b₀ k = b₀ * ((k : ℝ) + 1) := by rfl

/-- Initial value `eagB b₀ 0 = b₀`. -/
theorem eagB_zero (b₀ : ℝ) : eagB b₀ 0 = b₀ := by
  rw [eagB_apply]
  ring

/-- Positivity of `eagB b₀ k` for `0 < b₀`. -/
theorem eagB_pos {b₀ : ℝ} (hb₀ : 0 < b₀) (k : ℕ) : 0 < eagB b₀ k := by
  rw [eagB_apply]
  positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- EAG Lyapunov potential function
$\mathcal{V}_k = a_k \|w^k\|^2 + b_k \langle w^k, x^k - x^0 \rangle$. -/
noncomputable def eagPotential (a b : ℕ → ℝ) (F : H → H) (x ξ : ℕ → H) (k : ℕ) : ℝ :=
  a k * ‖eagW F x ξ k‖ ^ 2 + b k * ⟪eagW F x ξ k, x k - x 0⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2302_04099.eagPotential`. -/
theorem eagPotential_def (a b : ℕ → ℝ) (F : H → H) (x ξ : ℕ → H) :
    eagPotential a b F x ξ =
      fun k ↦ a k * ‖eagW F x ξ k‖ ^ 2 + b k * ⟪eagW F x ξ k, x k - x 0⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.eagPotential`. -/
@[simp, grind =]
theorem eagPotential_apply (a b : ℕ → ℝ) (F : H → H) (x ξ : ℕ → H) (k : ℕ) :
    eagPotential a b F x ξ k =
      a k * ‖eagW F x ξ k‖ ^ 2 + b k * ⟪eagW F x ξ k, x k - x 0⟫_ℝ := by rfl

/-- Initial potential value $\mathcal{V}_0 = \frac{b_0 \eta}{2} \|F(x^0) + \xi^0\|^2$. -/
theorem eagPotential_zero_eq (η ρ b₀ : ℝ) (F : H → H) (x ξ : ℕ → H) :
    eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ 0 = b₀ * η / 2 * ‖eagW F x ξ 0‖ ^ 2 := by
  rw [eagPotential_apply, eagA_zero, sub_self, inner_zero_right, mul_zero, add_zero]

end PotentialDefs

section PotentialAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eag_norm_sub_sq (u v : H) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

private lemma eag_x_succ_sub_eq {F : H → H} {T : H → Set H} {ρ η : ℝ} {τ ηHat : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsEAGSeq F T ρ η τ ηHat x y ξ) (k : ℕ) :
    x (k + 1) - x k =
      -(τ k) • (x k - x 0) - η • eagWHat F y ξ k + (2 * ρ * (1 - τ k)) • eagW F x ξ k := by
  have hx := hseq.x_succ k
  rw [eagWHat_apply, eagW_apply, neg_smul, ← smul_neg, show -(x k - x 0) = x 0 - x k by abel]
  rw [hx]
  abel

private lemma eag_x_succ_sub_alt {F : H → H} {T : H → Set H} {ρ η : ℝ} {τ ηHat : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsEAGSeq F T ρ η τ ηHat x y ξ) {k : ℕ} (hτ : 1 - τ k ≠ 0) :
    x (k + 1) - x k =
      -(τ k / (1 - τ k)) • (x (k + 1) - x 0) - (η / (1 - τ k)) • eagWHat F y ξ k +
        (2 * ρ) • eagW F x ξ k := by
  refine smul_right_injective H hτ ?_
  dsimp only
  have h1 := eag_x_succ_sub_eq hseq k
  have hdiff : x k - x 0 = (x (k + 1) - x 0) - (x (k + 1) - x k) := by abel
  have hmul_lhs : (1 - τ k) • (x (k + 1) - x k) =
      -(τ k) • (x (k + 1) - x 0) - η • eagWHat F y ξ k +
        (2 * ρ * (1 - τ k)) • eagW F x ξ k := by
    rw [sub_smul, one_smul]
    calc (x (k + 1) - x k) - τ k • (x (k + 1) - x k)
        = (-(τ k) • ((x (k + 1) - x 0) - (x (k + 1) - x k)) - η • eagWHat F y ξ k +
            (2 * ρ * (1 - τ k)) • eagW F x ξ k) - τ k • (x (k + 1) - x k) := by
          rw [← hdiff, ← h1]
      _ = -(τ k) • (x (k + 1) - x 0) - η • eagWHat F y ξ k +
            (2 * ρ * (1 - τ k)) • eagW F x ξ k := by
          module
  calc (1 - τ k) • (x (k + 1) - x k)
      = -(τ k) • (x (k + 1) - x 0) - η • eagWHat F y ξ k +
          (2 * ρ * (1 - τ k)) • eagW F x ξ k := hmul_lhs
    _ = (1 - τ k) • (-(τ k / (1 - τ k)) • (x (k + 1) - x 0)) -
          (1 - τ k) • ((η / (1 - τ k)) • eagWHat F y ξ k) +
          (1 - τ k) • ((2 * ρ) • eagW F x ξ k) := by
        rw [smul_smul, smul_smul, smul_smul, mul_neg, mul_div_cancel₀ _ hτ,
          mul_div_cancel₀ _ hτ, mul_comm (1 - τ k) (2 * ρ)]
    _ = (1 - τ k) • (-(τ k / (1 - τ k)) • (x (k + 1) - x 0) -
          (η / (1 - τ k)) • eagWHat F y ξ k + (2 * ρ) • eagW F x ξ k) := by
        rw [← smul_sub, ← smul_add]

private lemma eag_x_succ_sub_y_eq {F : H → H} {T : H → Set H} {ρ η : ℝ} {τ ηHat : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsEAGSeq F T ρ η τ ηHat x y ξ) (k : ℕ) :
    x (k + 1) - y k = -η • eagWHat F y ξ k + ηHat k • eagW F x ξ k := by
  calc x (k + 1) - y k
      = (x k + τ k • (x 0 - x k) - η • (F (y k) + ξ (k + 1)) +
          (2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) - y k := by rw [hseq.x_succ k]
    _ = (x k + τ k • (x 0 - x k) - η • (F (y k) + ξ (k + 1)) +
          (2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) -
        (x k + τ k • (x 0 - x k) - (ηHat k - 2 * ρ * (1 - τ k)) • (F (x k) + ξ k)) := by
        congr 1; exact hseq.y_eq k
    _ = -η • eagWHat F y ξ k + ηHat k • eagW F x ξ k := by
        rw [eagWHat_apply, eagW_apply]
        module

private lemma eag_cohypo_step {F : H → H} {T : H → Set H} {ρ η : ℝ}
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    {x y ξ : ℕ → H} (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ) (k : ℕ) :
    0 ≤ eagTau k * ⟪eagW F x ξ k, x k - x 0⟫_ℝ -
        (eagTau k / (1 - eagTau k)) * ⟪eagW F x ξ (k + 1), x (k + 1) - x 0⟫_ℝ +
        η * ⟪eagW F x ξ k, eagWHat F y ξ k⟫_ℝ -
        (η / (1 - eagTau k)) * ⟪eagW F x ξ (k + 1), eagWHat F y ξ k⟫_ℝ +
        ρ * ‖eagW F x ξ (k + 1)‖ ^ 2 - ρ * (1 - 2 * eagTau k) * ‖eagW F x ξ k‖ ^ 2 := by
  have hle := hco (hseq.w_mem (k + 1)) (hseq.w_mem k)
  have hineq : 0 ≤ ⟪eagW F x ξ (k + 1) - eagW F x ξ k, x (k + 1) - x k⟫_ℝ +
      ρ * ‖eagW F x ξ (k + 1) - eagW F x ξ k‖ ^ 2 := by linarith
  have h1 : ⟪eagW F x ξ (k + 1), x (k + 1) - x k⟫_ℝ =
      -(eagTau k / (1 - eagTau k)) * ⟪eagW F x ξ (k + 1), x (k + 1) - x 0⟫_ℝ -
        (η / (1 - eagTau k)) * ⟪eagW F x ξ (k + 1), eagWHat F y ξ k⟫_ℝ +
        (2 * ρ) * ⟪eagW F x ξ (k + 1), eagW F x ξ k⟫_ℝ := by
    rw [eag_x_succ_sub_alt hseq (one_sub_eagTau_pos k).ne', inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : ⟪eagW F x ξ k, x (k + 1) - x k⟫_ℝ =
      -(eagTau k) * ⟪eagW F x ξ k, x k - x 0⟫_ℝ -
        η * ⟪eagW F x ξ k, eagWHat F y ξ k⟫_ℝ +
        (2 * ρ * (1 - eagTau k)) * ‖eagW F x ξ k‖ ^ 2 := by
    rw [eag_x_succ_sub_eq hseq k, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [inner_sub_left, h1, h2, eag_norm_sub_sq] at hineq
  linarith

private lemma eag_lipschitz_step {L : ℝ≥0} {F : H → H} {T : H → Set H} {ρ η : ℝ}
    (hF : LipschitzWith L F)
    {x y ξ : ℕ → H} (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ) (k : ℕ) :
    0 ≤ (L : ℝ) ^ 2 * (η ^ 2 * ‖eagWHat F y ξ k‖ ^ 2 -
        2 * η * eagEtaHat η k * ⟪eagWHat F y ξ k, eagW F x ξ k⟫_ℝ +
        (eagEtaHat η k) ^ 2 * ‖eagW F x ξ k‖ ^ 2) -
        (‖eagW F x ξ (k + 1)‖ ^ 2 - 2 * ⟪eagW F x ξ (k + 1), eagWHat F y ξ k⟫_ℝ +
          ‖eagWHat F y ξ k‖ ^ 2) := by
  have hdiff : eagW F x ξ (k + 1) - eagWHat F y ξ k = F (x (k + 1)) - F (y k) := by
    rw [eagW_apply, eagWHat_apply]
    abel
  have hlip : ‖eagW F x ξ (k + 1) - eagWHat F y ξ k‖ ≤ (L : ℝ) * ‖x (k + 1) - y k‖ := by
    rw [hdiff]
    simpa only [dist_eq_norm] using hF.dist_le_mul (x (k + 1)) (y k)
  have hsq : ‖eagW F x ξ (k + 1) - eagWHat F y ξ k‖ ^ 2 ≤
      ((L : ℝ) * ‖x (k + 1) - y k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [mul_pow, eag_norm_sub_sq] at hsq
  have hxy : ‖x (k + 1) - y k‖ ^ 2 =
      η ^ 2 * ‖eagWHat F y ξ k‖ ^ 2 -
        2 * η * eagEtaHat η k * ⟪eagWHat F y ξ k, eagW F x ξ k⟫_ℝ +
        (eagEtaHat η k) ^ 2 * ‖eagW F x ξ k‖ ^ 2 := by
    rw [eag_x_succ_sub_y_eq hseq k, show -η • eagWHat F y ξ k + eagEtaHat η k • eagW F x ξ k =
      eagEtaHat η k • eagW F x ξ k - η • eagWHat F y ξ k by module, eag_norm_sub_sq,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (eagW F x ξ k) (eagWHat F y ξ k)]
    ring
  rw [hxy] at hsq
  linarith

/-- Exact one-step Lyapunov descent inequality for the EAG method. -/
theorem eagPotential_sub_succ_ge {L : ℝ≥0} {F : H → H} {T : H → Set H} {ρ η b₀ : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (k : ℕ) :
    η * (1 - (L : ℝ) ^ 2 * η ^ 2) * eagB b₀ (k + 1) / (2 * eagTau k) *
        ‖eagWHat F y ξ k - (1 - eagTau k) • eagW F x ξ k‖ ^ 2 ≤
      eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ k -
        eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ (k + 1) := by
  have hc1 := eag_cohypo_step hco hseq k
  have hc2 := eag_lipschitz_step hF hseq k
  have hwt1 : 0 ≤ eagB b₀ k / eagTau k :=
    div_nonneg (eagB_pos hb₀ k).le (eagTau_pos k).le
  have hwt2 : 0 ≤ η * eagB b₀ (k + 1) / (2 * eagTau k) :=
    div_nonneg (mul_nonneg hη.le (eagB_pos hb₀ (k + 1)).le) (by linarith [eagTau_pos k])
  have hcomb : 0 ≤ (eagB b₀ k / eagTau k) * _ + (η * eagB b₀ (k + 1) / (2 * eagTau k)) * _ :=
    add_nonneg (mul_nonneg hwt1 hc1) (mul_nonneg hwt2 hc2)
  have hnorm_rhs : ‖eagWHat F y ξ k - (1 - eagTau k) • eagW F x ξ k‖ ^ 2 =
      ‖eagWHat F y ξ k‖ ^ 2 - 2 * (1 - eagTau k) * ⟪eagWHat F y ξ k, eagW F x ξ k⟫_ℝ +
        (1 - eagTau k) ^ 2 * ‖eagW F x ξ k‖ ^ 2 := by
    rw [eag_norm_sub_sq, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hcomm : ⟪eagW F x ξ k, eagWHat F y ξ k⟫_ℝ = ⟪eagWHat F y ξ k, eagW F x ξ k⟫_ℝ :=
    real_inner_comm _ _
  have h1sub : 1 - eagTau k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := one_sub_eagTau k
  have h1sub2 : 1 - 2 * eagTau k = ((k : ℝ) : ℝ) / ((k : ℝ) + 2) := by
    rw [eagTau_apply]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk2]
    ring
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hid :
      (eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ k -
          eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ (k + 1)) -
        η * (1 - (L : ℝ) ^ 2 * η ^ 2) * eagB b₀ (k + 1) / (2 * eagTau k) *
          ‖eagWHat F y ξ k - (1 - eagTau k) • eagW F x ξ k‖ ^ 2 =
      (eagB b₀ k / eagTau k) *
        (eagTau k * ⟪eagW F x ξ k, x k - x 0⟫_ℝ -
          (eagTau k / (1 - eagTau k)) * ⟪eagW F x ξ (k + 1), x (k + 1) - x 0⟫_ℝ +
          η * ⟪eagW F x ξ k, eagWHat F y ξ k⟫_ℝ -
          (η / (1 - eagTau k)) * ⟪eagW F x ξ (k + 1), eagWHat F y ξ k⟫_ℝ +
          ρ * ‖eagW F x ξ (k + 1)‖ ^ 2 - ρ * (1 - 2 * eagTau k) * ‖eagW F x ξ k‖ ^ 2) +
      (η * eagB b₀ (k + 1) / (2 * eagTau k)) *
        ((L : ℝ) ^ 2 * (η ^ 2 * ‖eagWHat F y ξ k‖ ^ 2 -
          2 * η * eagEtaHat η k * ⟪eagWHat F y ξ k, eagW F x ξ k⟫_ℝ +
          (eagEtaHat η k) ^ 2 * ‖eagW F x ξ k‖ ^ 2) -
          (‖eagW F x ξ (k + 1)‖ ^ 2 - 2 * ⟪eagW F x ξ (k + 1), eagWHat F y ξ k⟫_ℝ +
            ‖eagWHat F y ξ k‖ ^ 2)) := by
    rw [hnorm_rhs, hcomm]
    simp only [eagPotential_apply, eagA_apply, eagB_apply, eagEtaHat_apply, Nat.cast_add,
      Nat.cast_one]
    rw [h1sub2, h1sub, eagTau_apply]
    set t : ℝ := (k : ℝ) + 1
    have hkt : (k : ℝ) = t - 1 := by ring
    rw [hkt, show t - 1 + 2 = t + 1 by ring]
    have ht_ne : t ≠ 0 := hk1
    have ht1_ne : t + 1 ≠ 0 := by dsimp only [t]; positivity
    field_simp [ht_ne, ht1_ne]
    ring
  linarith

/-- Nonincreasing Lyapunov property $\mathcal{V}_{k+1} \le \mathcal{V}_k$ when $L \eta \le 1$. -/
theorem eagPotential_succ_le {L : ℝ≥0} {F : H → H} {T : H → Set H} {ρ η b₀ : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1) (k : ℕ) :
    eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ (k + 1) ≤
      eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ k := by
  have hdesc := eagPotential_sub_succ_ge hF hco hseq hb₀ hη k
  have hLη_sq : (L : ℝ) ^ 2 * η ^ 2 ≤ 1 := by
    have hprod : ((L : ℝ) * η) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg L.coe_nonneg hη.le) hLη 2
    linarith [show ((L : ℝ) * η) ^ 2 = (L : ℝ) ^ 2 * η ^ 2 by ring]
  have hrhs_nn : 0 ≤ η * (1 - (L : ℝ) ^ 2 * η ^ 2) * eagB b₀ (k + 1) / (2 * eagTau k) *
      ‖eagWHat F y ξ k - (1 - eagTau k) • eagW F x ξ k‖ ^ 2 := by
    have hcoeff : 0 ≤ η * (1 - (L : ℝ) ^ 2 * η ^ 2) * eagB b₀ (k + 1) / (2 * eagTau k) :=
      div_nonneg (mul_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hLη_sq))
        (eagB_pos hb₀ (k + 1)).le) (by linarith [eagTau_pos k])
    exact mul_nonneg hcoeff (sq_nonneg _)
  linarith

/-- Global Lyapunov upper bound $\mathcal{V}_k \le \mathcal{V}_0$ for all $k \in \mathbb{N}$. -/
theorem eagPotential_le_zero {L : ℝ≥0} {F : H → H} {T : H → Set H} {ρ η b₀ : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1) (k : ℕ) :
    eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ k ≤
      eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (eagPotential_succ_le hF hco hseq hb₀ hη hLη k).trans ih

/-- Lower bound on the EAG Lyapunov potential relative to any solution
$x^\star \in \mathrm{zer}(F + T)$. -/
theorem eagPotential_lower_bound {F : H → H} {T : H → Set H} {ρ η b₀ : ℝ} {x ξ : ℕ → H}
    {xStar : H} (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hξ : ∀ k, ξ k ∈ T (x k))
    (hb₀ : 0 < b₀) (hη_gt : 2 * ρ < η) (k : ℕ) :
    b₀ * (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖eagW F x ξ k‖ ^ 2 -
        b₀ / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤
      eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ k := by
  have hw_mem : eagW F x ξ k ∈ opAdd (ofFun F) T (x k) :=
    mem_opAdd_iff.mpr ⟨F (x k), mem_ofFun_iff.mpr rfl, ξ k, hξ k, rfl⟩
  have hminty : -ρ * ‖eagW F x ξ k‖ ^ 2 ≤ ⟪eagW F x ξ k, x k - xStar⟫_ℝ :=
    hco.isWeakMintyAt hxStar hw_mem
  have hsplit : ⟪eagW F x ξ k, x k - x 0⟫_ℝ =
      ⟪eagW F x ξ k, x k - xStar⟫_ℝ - ⟪eagW F x ξ k, x 0 - xStar⟫_ℝ := by
    rw [show x k - x 0 = (x k - xStar) - (x 0 - xStar) by abel, inner_sub_right]
  have hcs : ⟪eagW F x ξ k, x 0 - xStar⟫_ℝ ≤ ‖eagW F x ξ k‖ * ‖x 0 - xStar‖ :=
    real_inner_le_norm _ _
  have hbk_pos : 0 < eagB b₀ k := eagB_pos hb₀ k
  have hηρ_pos : 0 < η - 2 * ρ := sub_pos.mpr hη_gt
  have hyoung : eagB b₀ k * (‖eagW F x ξ k‖ * ‖x 0 - xStar‖) ≤
      (η - 2 * ρ) * (eagB b₀ k) ^ 2 / (4 * b₀) * ‖eagW F x ξ k‖ ^ 2 +
        b₀ / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2 := by
    have hsq : 0 ≤ ((η - 2 * ρ) * eagB b₀ k * ‖eagW F x ξ k‖ -
        2 * b₀ * ‖x 0 - xStar‖) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ ((η - 2 * ρ) * eagB b₀ k * ‖eagW F x ξ k‖ -
        2 * b₀ * ‖x 0 - xStar‖) ^ 2 / (4 * b₀ * (η - 2 * ρ)) :=
      div_nonneg hsq (by positivity)
    have hrew : ((η - 2 * ρ) * eagB b₀ k * ‖eagW F x ξ k‖ -
          2 * b₀ * ‖x 0 - xStar‖) ^ 2 / (4 * b₀ * (η - 2 * ρ)) =
        ((η - 2 * ρ) * (eagB b₀ k) ^ 2 / (4 * b₀) * ‖eagW F x ξ k‖ ^ 2 +
          b₀ / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2) -
          eagB b₀ k * (‖eagW F x ξ k‖ * ‖x 0 - xStar‖) := by
      field_simp [hb₀.ne', hηρ_pos.ne']
      ring
    linarith
  have hpot_ge : (eagA η ρ b₀ k - ρ * eagB b₀ k - (η - 2 * ρ) * (eagB b₀ k) ^ 2 / (4 * b₀)) *
      ‖eagW F x ξ k‖ ^ 2 - b₀ / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤
      eagPotential (eagA η ρ b₀) (eagB b₀) F x ξ k := by
    rw [eagPotential_apply, hsplit]
    have hm1 : eagB b₀ k * (-ρ * ‖eagW F x ξ k‖ ^ 2) ≤ eagB b₀ k * ⟪eagW F x ξ k, x k - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hminty hbk_pos.le
    have hm2 : eagB b₀ k * ⟪eagW F x ξ k, x 0 - xStar⟫_ℝ ≤
        eagB b₀ k * (‖eagW F x ξ k‖ * ‖x 0 - xStar‖) :=
      mul_le_mul_of_nonneg_left hcs hbk_pos.le
    linarith
  have hcoeff : eagA η ρ b₀ k - ρ * eagB b₀ k - (η - 2 * ρ) * (eagB b₀ k) ^ 2 / (4 * b₀) =
      b₀ * (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 := by
    rw [eagA_apply, eagB_apply]
    field_simp [hb₀.ne']
    ring
  rwa [hcoeff] at hpot_ge

end PotentialAnalysis

/-! ### Main Last-Iterate Convergence Theorems -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **EAG $O(1/k)$ last-iterate convergence rate**: under $\rho$-co-hypomonotonicity of $F + T$,
$L$-Lipschitz continuity of $F$, and step size $\eta > 0$ with $2\rho < \eta$ and $L\eta \le 1$,
every EAG sequence satisfies
$\|F(x^k) + \xi^k\|^2 \le \frac{4\|x^0 - x^\star\|^2 + 2\eta(\eta - 2\rho)\|F(x^0) + \xi^0\|^2}
{(\eta - 2\rho)^2 (k + 1)^2}$ for all $k \in \mathbb{N}$ and $x^\star \in \mathrm{zer}(F + T)$.
-/
theorem eag_convergence {L : ℝ≥0} {F : H → H} {T : H → Set H} {ρ η : ℝ} {x y ξ : ℕ → H}
    {xStar : H} (hF : LipschitzWith L F) (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hη_pos : 0 < η) (hη_gt : 2 * ρ < η)
    (hLη : (L : ℝ) * η ≤ 1) (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ) (k : ℕ) :
    ‖F (x k) + ξ k‖ ^ 2 ≤
      (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
        ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hlow := eagPotential_lower_bound hco hxStar hseq.xi_mem zero_lt_one hη_gt k
  have hup := (eagPotential_le_zero hF hco hseq zero_lt_one hη_pos hLη k).trans_eq
    (eagPotential_zero_eq η ρ 1 F x ξ)
  have hle := hlow.trans hup
  have hηρ_pos : 0 < η - 2 * ρ := sub_pos.mpr hη_gt
  have hdenom_pos : 0 < (η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hdenom_pos]
  have hmul : 4 * (η - 2 * ρ) * (1 * (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 *
        ‖eagW F x ξ k‖ ^ 2 - 1 / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2) ≤
      4 * (η - 2 * ρ) * (1 * η / 2 * ‖eagW F x ξ 0‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hlhs : 4 * (η - 2 * ρ) * (1 * (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 *
        ‖eagW F x ξ k‖ ^ 2 - 1 / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2) =
      ‖F (x k) + ξ k‖ ^ 2 * ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) - 4 * ‖x 0 - xStar‖ ^ 2 := by
    rw [eagW_apply]
    field_simp [hηρ_pos.ne']
  have hrhs : 4 * (η - 2 * ρ) * (1 * η / 2 * ‖eagW F x ξ 0‖ ^ 2) =
      2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2 := by
    rw [eagW_apply]
    ring
  linarith

/-- Corollary of `Papers.arxiv_2302_04099.eag_convergence` under the explicit step-size
condition $0 < L$ and $\eta \le L^{-1}$. -/
theorem eag_convergence_of_le_inv {L : ℝ≥0} {F : H → H} {T : H → Set H} {ρ η : ℝ}
    {x y ξ : ℕ → H} {xStar : H} (hF : LipschitzWith L F)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hL : 0 < (L : ℝ)) (hη_pos : 0 < η)
    (hη_gt : 2 * ρ < η) (hη_le : η ≤ (L : ℝ)⁻¹)
    (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ) (k : ℕ) :
    ‖F (x k) + ξ k‖ ^ 2 ≤
      (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
        ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hLη : (L : ℝ) * η ≤ 1 := by
    calc (L : ℝ) * η ≤ (L : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hη_le hL.le
      _ = 1 := mul_inv_cancel₀ hL.ne'
  exact eag_convergence hF hco hxStar hη_pos hη_gt hLη hseq k

/-- **EAG forward-backward residual $O(1/k)$ rate**: when $T$ also admits a $1$-Lipschitz
single-valued resolvent $J$, the forward-backward residual $\mathcal{G}_\eta(x^k)$ satisfies the
same $O(1/k^2)$ squared-norm bound. -/
theorem eag_convergence_fbResidual {L : ℝ≥0} {F J : H → H} {T : H → Set H} {ρ η : ℝ}
    {x y ξ : ℕ → H} {xStar : H} (hF : LipschitzWith L F)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hJ : HasSingleValuedResolvent T η J)
    (hJ_lip : LipschitzWith 1 J) (hη_pos : 0 < η) (hη_gt : 2 * ρ < η)
    (hLη : (L : ℝ) * η ≤ 1) (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ) (k : ℕ) :
    ‖fbResidual F J η (x k)‖ ^ 2 ≤
      (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
        ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hfb : ‖fbResidual F J η (x k)‖ ≤ ‖eagW F x ξ k‖ :=
    norm_fbResidual_le_norm_of_mem hη_pos hJ hJ_lip (hseq.w_mem k)
  have hsq : ‖fbResidual F J η (x k)‖ ^ 2 ≤ ‖F (x k) + ξ k‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfb 2
  exact hsq.trans (eag_convergence hF hco hxStar hη_pos hη_gt hLη hseq k)

/-- Corollary of `Papers.arxiv_2302_04099.eag_convergence_fbResidual` under $0 < L$ and
$\eta \le L^{-1}$. -/
theorem eag_convergence_fbResidual_of_le_inv {L : ℝ≥0} {F J : H → H} {T : H → Set H} {ρ η : ℝ}
    {x y ξ : ℕ → H} {xStar : H} (hF : LipschitzWith L F)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hJ : HasSingleValuedResolvent T η J)
    (hJ_lip : LipschitzWith 1 J) (hL : 0 < (L : ℝ)) (hη_pos : 0 < η)
    (hη_gt : 2 * ρ < η) (hη_le : η ≤ (L : ℝ)⁻¹)
    (hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ) (k : ℕ) :
    ‖fbResidual F J η (x k)‖ ^ 2 ≤
      (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
        ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hLη : (L : ℝ) * η ≤ 1 := by
    calc (L : ℝ) * η ≤ (L : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hη_le hL.le
      _ = 1 := mul_inv_cancel₀ hL.ne'
  exact eag_convergence_fbResidual hF hco hxStar hJ hJ_lip hη_pos hη_gt hLη hseq k

end Convergence

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Non-degenerate intended-domain witness for EAG convergence on `EuclideanSpace ℝ (Fin 2)` using
the genuinely non-monotone, $\rho$-co-hypomonotone planar spiral operator
`F = planarSpiralOp (-1 / 5) 1`, $T \equiv \{0\}$, $J = \mathrm{id}$, $x_0 = (1, 0) \ne 0$,
$\eta = L^{-1}$, and `eagIter`. -/
theorem exists_nontrivial_eag_convergence_witness :
    ∃ (L : ℝ≥0) (ρ η : ℝ)
      (F J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (x y ξ : ℕ → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ 0 < (L : ℝ) ∧ 2 * (L : ℝ) * ρ < 1 ∧
      0 < η ∧ 2 * ρ < η ∧ (L : ℝ) * η ≤ 1 ∧
      LipschitzWith L F ∧ IsSetCohypomonotone ρ (opAdd (ofFun F) T) ∧
      ¬ IsSetMonotone (opAdd (ofFun F) T) ∧
      xStar ∈ zeroSet (opAdd (ofFun F) T) ∧
      HasSingleValuedResolvent T η J ∧ LipschitzWith 1 J ∧
      IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ ∧
      (∀ k, (x k, y k, ξ k) = eagIter F J ρ η eagTau (eagEtaHat η) (x 0) (ξ 0) k) ∧
      x 0 ≠ 0 ∧ F (x 0) + ξ 0 ≠ 0 ∧ fbResidual F J η (x 0) ≠ 0 ∧
      (∀ k, ‖F (x k) + ξ k‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
          ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2)) ∧
      (∀ k, ‖fbResidual F J η (x k)‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
          ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
  let a : ℝ := -1 / 5
  let b : ℝ := 1
  let L : ℝ≥0 := ⟨Real.sqrt (a ^ 2 + b ^ 2), Real.sqrt_nonneg _⟩
  let ρ : ℝ := -a / (a ^ 2 + b ^ 2)
  let η : ℝ := (L : ℝ)⁻¹
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp a b
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let seq := eagIter F id ρ η eagTau (eagEtaHat η) x₀ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).2.1
  let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).2.2
  have hab : 0 < a ^ 2 + b ^ 2 := by norm_num [a, b]
  have hρ_pos : 0 < ρ := by norm_num [ρ, a, b]
  have hL_pos : 0 < (L : ℝ) := Real.sqrt_pos.mpr hab
  have h2Lρ : 2 * (L : ℝ) * ρ < 1 := by
    have hsq : (2 * (L : ℝ) * ρ) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, mul_pow]
      have hLsq : (L : ℝ) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
      rw [hLsq]
      norm_num [ρ, a, b]
    have hnn : 0 ≤ 2 * (L : ℝ) * ρ := by positivity
    nlinarith
  have hη_pos : 0 < η := inv_pos.mpr hL_pos
  have hη_gt : 2 * ρ < η := by
    have hmul := mul_lt_mul_of_pos_right h2Lρ hη_pos
    have hLη_eq : (L : ℝ) * η = 1 := mul_inv_cancel₀ hL_pos.ne'
    calc 2 * ρ = 2 * ((L : ℝ) * η) * ρ := by rw [hLη_eq, mul_one]
      _ = 2 * (L : ℝ) * ρ * η := by ring
      _ < 1 * η := hmul
      _ = η := one_mul η
  have hLη : (L : ℝ) * η ≤ 1 := (mul_inv_cancel₀ hL_pos.ne').le
  have hF_lip : LipschitzWith L F := lipschitzWith_planarSpiralOp a b
  have hop_eq : opAdd (ofFun F) T = ofFun F := by
    funext u
    ext v
    simp [mem_opAdd_iff, mem_ofFun_iff, T, eq_comm]
  have hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T) := by
    rw [hop_eq]
    exact isSetCohypomonotone_planarSpiralOp hab
  have hnot_mono : ¬ IsSetMonotone (opAdd (ofFun F) T) := by
    rw [hop_eq]
    exact not_isSetMonotone_planarSpiralOp (b := b) (by norm_num [a])
  have hxStar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun F) T) := by
    rw [hop_eq, zeroSet_ofFun]
    exact planarSpiralOp_zero a b
  have hJ_res : HasSingleValuedResolvent T η id := by
    intro u
    ext v
    simp only [mem_setResolvent_iff, Set.mem_singleton_iff, id_eq, T, smul_zero, add_zero,
      exists_eq_left]
  have hJ_lip : LipschitzWith 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    LipschitzWith.id
  have hJ_mem : ∀ u, (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) u ∈
      setResolvent T η u := fun u ↦ hJ_res.mem_setResolvent u
  have hseq : IsEAGSeq F T ρ η eagTau (eagEtaHat η) x y ξ :=
    isEAGSeq_eagIter hJ_mem hη_pos.ne' (Set.mem_singleton 0)
  have hx0_eq : x 0 = x₀ := rfl
  have hξ0_eq : ξ 0 = 0 := rfl
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    change (1 : ℝ) = 0 at h00
    norm_num at h00
  have hFx0_ne : F (x 0) + ξ 0 ≠ 0 := by
    intro h0
    have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    rw [PiLp.add_apply, hx0_eq, hξ0_eq, PiLp.zero_apply, add_zero] at h01
    have hF1 : F x₀ 1 = 1 := by
      dsimp only [F, x₀]
      rw [planarSpiralOp_apply_one]
      change b * (1 : ℝ) + a * 0 = 1
      norm_num [a, b]
    rw [hF1] at h01
    norm_num at h01
  have hfb0_ne : fbResidual F id η (x 0) ≠ 0 := by
    intro h0
    rw [fbResidual_apply, id_eq, sub_sub_cancel, inv_smul_smul₀ hη_pos.ne'] at h0
    apply hFx0_ne
    rw [h0, hξ0_eq, add_zero]
  refine ⟨L, ρ, η, F, id, T, x, y, ξ, 0, hρ_pos, hL_pos, h2Lρ, hη_pos, hη_gt, hLη, hF_lip,
    hco, hnot_mono, hxStar, hJ_res, hJ_lip, hseq, fun k ↦ rfl, hx0_ne, hFx0_ne, hfb0_ne, ?_, ?_⟩
  · exact eag_convergence hF_lip hco hxStar hη_pos hη_gt hLη hseq
  · exact eag_convergence_fbResidual hF_lip hco hxStar hJ_res hJ_lip hη_pos hη_gt hLη hseq

end Witness

end Papers.arxiv_2302_04099
