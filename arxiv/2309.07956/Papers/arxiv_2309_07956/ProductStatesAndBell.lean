module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v3, https://arxiv.org/abs/2309.07956v3, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2309_07956.TwistedPurity
import Mathlib.Tactic.Positivity

/-!
# Product States and Bell-Like Fermionic States

This module formalizes the first part of Appendix D (`\label{app:bell_therm_purity}`, Eqs.
(35)–(39)) of *Classifying fermionic states via many-body correlation measures*
(`arXiv:2309.07956v3`):
- Subsystem fermionic wedge products $\ket{v_1} \wedge \ket{v_2}$ (`fockWedge`) and $p$-fold
  wedge powers $\ket{v}^{\wedge p}$ (`fockWedgePow`), together with the subsystem Plücker
  splitting $\Omega = \Omega_1 + \Omega_2$ and $[\Omega_1, \Omega_2] = 0$
  (`pluckerOp_eq_add_left_right`, `pluckerOpLeft_comm_right`).
- The twisted-purity generating function $Z(\ket{v}, \beta) = \sum_{k=0}^l \omega_k(\ket{v})
  \beta^{2k}$ (`purityGenFunc`), its exponential representation
  $Z(\ket{v}, \beta) = \|\exp(\beta \Omega)(\ket{v} \otimes \ket{v})\|^2$
  (`expPluckerOp_eq_normedSpace_exp`, `purityGenFunc_eq_twoCopyNormSq_expPluckerOp`), purity
  convolution (`twistedPurity_fockWedge`), and exact multiplicativity
  $Z(\ket{v_1} \wedge \ket{v_2}, \beta) = Z(\ket{v_1}, \beta) Z(\ket{v_2}, \beta)$
  (`purityGenFunc_fockWedge`, `purityGenFunc_fockWedgePow`).
- The 4-mode Bell-like state $\ket{\varphi} = \frac{1}{\sqrt{2}}(\ket{0,1} + \ket{2,3})$
  (`bellLikeState`) with $Z(\ket{\varphi}, \beta) = 1 + \beta^2 + \beta^4$,
  $Z(\ket{\varphi}^{\wedge p}, \beta) = (1 + \beta^2 + \beta^4)^p$, explicit $p = 3$ ($l = 12$)
  expansion (`purityGenFunc_bellLikeState_pow_three`), and $\ket{\varphi}^{\wedge p} \notin
  \mathcal{G}_k$ for $k \le 2p$ (`not_inCorrelatedClass_bellLikeState_pow`).

Thermodynamic Stirling/Gaussian asymptotics and log-derivative identities (L616, Eqs. (40)–(44))
are formalized in `SubsystemThermodynamics`. All declarations are proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

/-! ### 1. Disjoint-mode subsystem splitting and fermionic wedge product -/

section FockWedge

/-- Left-subsystem mode subset `S₁ ⊆ Fin l₁` extracted from `S ⊆ Fin (l₁ + l₂)`. -/
def leftModes {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) : Finset (Fin l₁) :=
  Finset.univ.filter fun i ↦ Fin.castAdd l₂ i ∈ S

theorem leftModes_def {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) :
    leftModes S = Finset.univ.filter fun i ↦ Fin.castAdd l₂ i ∈ S := by rfl

/-- Right-subsystem mode subset `S₂ ⊆ Fin l₂` extracted from `S ⊆ Fin (l₁ + l₂)`. -/
def rightModes {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) : Finset (Fin l₂) :=
  Finset.univ.filter fun j ↦ Fin.natAdd l₁ j ∈ S

theorem rightModes_def {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) :
    rightModes S = Finset.univ.filter fun j ↦ Fin.natAdd l₁ j ∈ S := by rfl

/-- Disjoint union of left modes `S₁ ⊆ Fin l₁` and shifted right modes `S₂ ⊆ Fin l₂`. -/
def joinModes {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    Finset (Fin (l₁ + l₂)) :=
  S₁.map (Fin.castAddEmb l₂) ∪ S₂.map (Fin.natAddEmb l₁)

theorem joinModes_def {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    joinModes S₁ S₂ = S₁.map (Fin.castAddEmb l₂) ∪ S₂.map (Fin.natAddEmb l₁) := by rfl

@[simp] theorem mem_leftModes {l₁ l₂ : ℕ} {S : Finset (Fin (l₁ + l₂))} {i : Fin l₁} :
    i ∈ leftModes S ↔ Fin.castAdd l₂ i ∈ S := by simp [leftModes_def]

@[simp] theorem mem_rightModes {l₁ l₂ : ℕ} {S : Finset (Fin (l₁ + l₂))} {j : Fin l₂} :
    j ∈ rightModes S ↔ Fin.natAdd l₁ j ∈ S := by simp [rightModes_def]

@[simp] theorem mem_joinModes_castAdd {l₁ l₂ : ℕ} {S₁ : Finset (Fin l₁)} {S₂ : Finset (Fin l₂)}
    {i : Fin l₁} : Fin.castAdd l₂ i ∈ joinModes S₁ S₂ ↔ i ∈ S₁ := by
  simp only [joinModes_def, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  refine ⟨fun h ↦ ?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
  rcases h with ⟨i', hi', h⟩ | ⟨j, _, h⟩
  · exact Fin.castAdd_injective l₁ l₂ h ▸ hi'
  · have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

@[simp] theorem mem_joinModes_natAdd {l₁ l₂ : ℕ} {S₁ : Finset (Fin l₁)} {S₂ : Finset (Fin l₂)}
    {j : Fin l₂} : Fin.natAdd l₁ j ∈ joinModes S₁ S₂ ↔ j ∈ S₂ := by
  simp only [joinModes_def, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  refine ⟨fun h ↦ ?_, fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
  rcases h with ⟨i, _, h⟩ | ⟨j', hj', h⟩
  · have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  · exact Fin.natAdd_injective l₂ l₁ h ▸ hj'

@[simp] theorem leftModes_joinModes {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    leftModes (joinModes S₁ S₂) = S₁ := by ext i; simp

@[simp] theorem rightModes_joinModes {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    rightModes (joinModes S₁ S₂) = S₂ := by ext j; simp

@[simp] theorem joinModes_leftModes_rightModes {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) :
    joinModes (leftModes S) (rightModes S) = S := by
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp

/-- Bijection between subsets of `Fin (l₁ + l₂)` and pairs of subsets of `Fin l₁` and `Fin l₂`. -/
def finsetSplitEquiv (l₁ l₂ : ℕ) :
    Finset (Fin (l₁ + l₂)) ≃ Finset (Fin l₁) × Finset (Fin l₂) where
  toFun S := (leftModes S, rightModes S)
  invFun p := joinModes p.1 p.2
  left_inv := joinModes_leftModes_rightModes
  right_inv p := Prod.ext (leftModes_joinModes p.1 p.2) (rightModes_joinModes p.1 p.2)

@[simp] theorem finsetSplitEquiv_apply {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) :
    finsetSplitEquiv l₁ l₂ S = (leftModes S, rightModes S) := by rfl

@[simp] theorem finsetSplitEquiv_symm_apply {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁))
    (S₂ : Finset (Fin l₂)) : (finsetSplitEquiv l₁ l₂).symm (S₁, S₂) = joinModes S₁ S₂ := by rfl

theorem disjoint_castAdd_natAdd {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    Disjoint (S₁.map (Fin.castAddEmb l₂)) (S₂.map (Fin.natAddEmb l₁)) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_map.mp hx₂ with ⟨j, _, h⟩
  have := congrArg Fin.val h
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem castAdd_lt_natAdd {l₁ l₂ : ℕ} {S₁ : Finset (Fin l₁)} {S₂ : Finset (Fin l₂)}
    {a b : Fin (l₁ + l₂)} (ha : a ∈ S₁.map (Fin.castAddEmb l₂))
    (hb : b ∈ S₂.map (Fin.natAddEmb l₁)) : a < b := by
  rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨j, _, rfl⟩
  change (Fin.castAdd l₂ i).val < (Fin.natAdd l₁ j).val
  simp only [Fin.val_castAdd, Fin.val_natAdd]; omega

@[simp] theorem card_joinModes {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    (joinModes S₁ S₂).card = S₁.card + S₂.card := by
  rw [joinModes_def, Finset.card_union_of_disjoint (disjoint_castAdd_natAdd S₁ S₂),
    Finset.card_map, Finset.card_map]

theorem card_leftModes_add_rightModes {l₁ l₂ : ℕ} (S : Finset (Fin (l₁ + l₂))) :
    (leftModes S).card + (rightModes S).card = S.card := by
  rw [← card_joinModes, joinModes_leftModes_rightModes]

@[simp] theorem leftModes_union {l₁ l₂ : ℕ} (A B : Finset (Fin (l₁ + l₂))) :
    leftModes (A ∪ B) = leftModes A ∪ leftModes B := by ext i; simp

@[simp] theorem rightModes_union {l₁ l₂ : ℕ} (A B : Finset (Fin (l₁ + l₂))) :
    rightModes (A ∪ B) = rightModes A ∪ rightModes B := by ext j; simp

@[simp] theorem leftModes_sdiff {l₁ l₂ : ℕ} (A B : Finset (Fin (l₁ + l₂))) :
    leftModes (A \ B) = leftModes A \ leftModes B := by ext i; simp

@[simp] theorem rightModes_sdiff {l₁ l₂ : ℕ} (A B : Finset (Fin (l₁ + l₂))) :
    rightModes (A \ B) = rightModes A \ rightModes B := by ext j; simp

@[simp] theorem joinModes_union {l₁ l₂ : ℕ} (A₁ B₁ : Finset (Fin l₁))
    (A₂ B₂ : Finset (Fin l₂)) :
    joinModes A₁ A₂ ∪ joinModes B₁ B₂ = joinModes (A₁ ∪ B₁) (A₂ ∪ B₂) :=
  (finsetSplitEquiv l₁ l₂).injective (by simp [finsetSplitEquiv_apply])

@[simp] theorem joinModes_sdiff {l₁ l₂ : ℕ} (A₁ B₁ : Finset (Fin l₁))
    (A₂ B₂ : Finset (Fin l₂)) :
    joinModes A₁ A₂ \ joinModes B₁ B₂ = joinModes (A₁ \ B₁) (A₂ \ B₂) :=
  (finsetSplitEquiv l₁ l₂).injective (by simp [finsetSplitEquiv_apply])

theorem joinModes_subset_iff {l₁ l₂ : ℕ} {A₁ B₁ : Finset (Fin l₁)}
    {A₂ B₂ : Finset (Fin l₂)} : joinModes A₁ A₂ ⊆ joinModes B₁ B₂ ↔ A₁ ⊆ B₁ ∧ A₂ ⊆ B₂ := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ mem_joinModes_castAdd.mp (h (mem_joinModes_castAdd.mpr hi)),
    fun j hj ↦ mem_joinModes_natAdd.mp (h (mem_joinModes_natAdd.mpr hj))⟩, fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  refine Fin.addCases (fun i hx ↦ mem_joinModes_castAdd.mpr (h₁ (mem_joinModes_castAdd.mp hx)))
    (fun j hx ↦ mem_joinModes_natAdd.mpr (h₂ (mem_joinModes_natAdd.mp hx))) x

private lemma shuffleSign_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪ β) (he : StrictMono e) (A B : Finset α) :
    shuffleSign (A.map e) (B.map e) = shuffleSign A B := by
  rw [shuffleSign_def, shuffleSign_def, inversions_def, inversions_def]; congr 1
  refine (Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
    (fun ⟨_, _⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hp ⊢
      exact ⟨⟨⟨_, hp.1.1, rfl⟩, ⟨_, hp.1.2, rfl⟩⟩, he hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
    (fun _ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hp
      rcases hp with ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hlt⟩
      exact ⟨(a, b), by simp [ha, hb, he.lt_iff_lt.mp (hae ▸ hbe ▸ hlt)],
        Prod.ext hae hbe⟩)).symm

/-- Shuffle sign of two joined subsystem subsets:
$\sigma(A_1 \sqcup A_2, R_1 \sqcup R_2) = (-1)^{|A_2| |R_1|} \sigma(A_1, R_1)
\sigma(A_2, R_2)$. -/
theorem shuffleSign_joinModes {l₁ l₂ : ℕ} (A₁ R₁ : Finset (Fin l₁))
    (A₂ R₂ : Finset (Fin l₂)) :
    shuffleSign (joinModes A₁ A₂) (joinModes R₁ R₂) =
      (-1 : ℤ) ^ (A₂.card * R₁.card) * shuffleSign A₁ R₁ * shuffleSign A₂ R₂ := by
  rw [joinModes_def, joinModes_def, shuffleSign_union_left (disjoint_castAdd_natAdd A₁ A₂),
    shuffleSign_union_right _ (disjoint_castAdd_natAdd R₁ R₂),
    shuffleSign_union_right _ (disjoint_castAdd_natAdd R₁ R₂),
    shuffleSign_map_strictMono (Fin.castAddEmb l₂) (fun _ _ h ↦ h),
    shuffleSign_map_strictMono (Fin.natAddEmb l₁) (fun _ _ h ↦ Nat.add_lt_add_left h l₁),
    shuffleSign_eq_one_of_lt fun _ ha _ hb ↦ castAdd_lt_natAdd ha hb,
    shuffleSign_comm (disjoint_castAdd_natAdd R₁ A₂).symm,
    shuffleSign_eq_one_of_lt fun _ ha _ hb ↦ castAdd_lt_natAdd ha hb,
    Finset.card_map, Finset.card_map]; ring

/-- Fermionic wedge product $\ket{v_1} \wedge \ket{v_2}$ of states on disjoint mode subsystems
`Fin l₁` and `Fin l₂`, embedded into `Fin (l₁ + l₂)`. -/
def fockWedge {l₁ l₂ : ℕ} (v₁ : FockSpace l₁) (v₂ : FockSpace l₂) : FockSpace (l₁ + l₂) :=
  fun S ↦ v₁ (leftModes S) * v₂ (rightModes S)

theorem fockWedge_def {l₁ l₂ : ℕ} (v₁ : FockSpace l₁) (v₂ : FockSpace l₂) :
    fockWedge v₁ v₂ = fun S ↦ v₁ (leftModes S) * v₂ (rightModes S) := by rfl

@[simp] theorem fockWedge_apply {l₁ l₂ : ℕ} (v₁ : FockSpace l₁) (v₂ : FockSpace l₂)
    (S : Finset (Fin (l₁ + l₂))) : fockWedge v₁ v₂ S = v₁ (leftModes S) * v₂ (rightModes S) := by
  rfl

theorem fockWedge_joinModes {l₁ l₂ : ℕ} (v₁ : FockSpace l₁) (v₂ : FockSpace l₂)
    (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    fockWedge v₁ v₂ (joinModes S₁ S₂) = v₁ S₁ * v₂ S₂ := by simp

@[simp] theorem fockWedge_fockBasis {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁)) (S₂ : Finset (Fin l₂)) :
    fockWedge (fockBasis S₁) (fockBasis S₂) = fockBasis (joinModes S₁ S₂) := by
  ext S; simp only [fockWedge_apply, fockBasis_apply]
  have heq : S = joinModes S₁ S₂ ↔ leftModes S = S₁ ∧ rightModes S = S₂ :=
    ⟨fun h ↦ h ▸ ⟨leftModes_joinModes _ _, rightModes_joinModes _ _⟩,
      fun ⟨h₁, h₂⟩ ↦ by rw [← h₁, ← h₂, joinModes_leftModes_rightModes]⟩
  split_ifs <;> simp_all

/-- On occupation basis states, `fockWedge` matches ordered creation $\Psi^\dagger_{S_2}
\Psi^\dagger_{S_1} \ket{\varnothing}$ because left modes precede right modes. -/
theorem fockWedge_fockBasis_eq_createMonomial {l₁ l₂ : ℕ} (S₁ : Finset (Fin l₁))
    (S₂ : Finset (Fin l₂)) :
    fockWedge (fockBasis S₁) (fockBasis S₂) =
      createMonomial (S₂.map (Fin.natAddEmb l₁))
        (createMonomial (S₁.map (Fin.castAddEmb l₂)) (fockVacuum (l₁ + l₂))) := by
  rw [fockWedge_fockBasis, createMonomial_fockVacuum, createMonomial_fockBasis,
    ite_eq_left_iff.mpr fun h ↦ absurd (disjoint_castAdd_natAdd S₁ S₂) h,
    shuffleSign_eq_one_of_lt fun _ ha _ hb ↦ castAdd_lt_natAdd ha hb,
    Int.cast_one, one_smul, joinModes_def]

/-- Wedge product preserves definite particle number: if $\ket{v_1} \in \mathcal{H}_{n_1}$ and
$\ket{v_2} \in \mathcal{H}_{n_2}$, then $\ket{v_1} \wedge \ket{v_2} \in
\mathcal{H}_{n_1 + n_2}$. -/
theorem isNParticleState_fockWedge {l₁ l₂ n₁ n₂ : ℕ} {v₁ : FockSpace l₁} {v₂ : FockSpace l₂}
    (h₁ : IsNParticleState n₁ v₁) (h₂ : IsNParticleState n₂ v₂) :
    IsNParticleState (n₁ + n₂) (fockWedge v₁ v₂) := by
  rw [isNParticleState_iff] at h₁ h₂ ⊢; intro S hS; rw [fockWedge_apply] at hS
  rw [← card_leftModes_add_rightModes S, h₁ _ (left_ne_zero_of_mul hS),
    h₂ _ (right_ne_zero_of_mul hS)]

/-- Multiplicativity of squared norm under subsystem wedge products. -/
@[simp] theorem fockNormSq_fockWedge {l₁ l₂ : ℕ} (v₁ : FockSpace l₁) (v₂ : FockSpace l₂) :
    fockNormSq (fockWedge v₁ v₂) = fockNormSq v₁ * fockNormSq v₂ := by
  rw [fockNormSq_def, fockNormSq_def, fockNormSq_def, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finsetSplitEquiv l₁ l₂) _ _ fun S ↦ by
    simp [finsetSplitEquiv_apply, fockWedge_apply, map_mul]

/-- Mode-reindexing equivalence on `FockSpace` induced by a cast `l₁ = l₂`. -/
def fockCast {l₁ l₂ : ℕ} (h : l₁ = l₂) : FockSpace l₁ ≃ₗ[ℂ] FockSpace l₂ where
  toFun v S := v (S.map (Fin.castOrderIso h.symm).toEquiv.toEmbedding)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun v S := v (S.map (Fin.castOrderIso h).toEquiv.toEmbedding)
  left_inv v := by ext S; dsimp only; congr 1; ext i; simp
  right_inv v := by ext S; dsimp only; congr 1; ext i; simp

@[simp] theorem fockCast_refl {l : ℕ} (v : FockSpace l) : fockCast rfl v = v := by
  ext S; change v (S.map _) = v S; congr 1; ext i; simp

theorem isNParticleState_fockCast {l₁ l₂ n : ℕ} (h : l₁ = l₂) {v : FockSpace l₁}
    (hv : IsNParticleState n v) : IsNParticleState n (fockCast h v) := by subst h; simpa using hv

theorem fockNormSq_fockCast {l₁ l₂ : ℕ} (h : l₁ = l₂) (v : FockSpace l₁) :
    fockNormSq (fockCast h v) = fockNormSq v := by subst h; simp

theorem twistedPurity_fockCast {l₁ l₂ : ℕ} (h : l₁ = l₂) (k : ℕ) (v : FockSpace l₁) :
    twistedPurity k (fockCast h v) = twistedPurity k v := by subst h; simp

/-- Iterated $p$-fold fermionic wedge power $\ket{v}^{\wedge p} \in \mathcal{H}(p \cdot l)$. -/
def fockWedgePow : (p : ℕ) → {l : ℕ} → FockSpace l → FockSpace (p * l)
  | 0, l, _ => fockCast (Nat.zero_mul l).symm (fockVacuum 0)
  | p + 1, l, v => fockCast (Nat.succ_mul p l).symm (fockWedge (fockWedgePow p v) v)

theorem fockWedgePow_zero {l : ℕ} (v : FockSpace l) :
    fockWedgePow 0 v = fockCast (Nat.zero_mul l).symm (fockVacuum 0) := by rfl

theorem fockWedgePow_succ (p : ℕ) {l : ℕ} (v : FockSpace l) :
    fockWedgePow (p + 1) v =
      fockCast (Nat.succ_mul p l).symm (fockWedge (fockWedgePow p v) v) := by rfl

/-- Particle number of $\ket{v}^{\wedge p}$: if $\ket{v} \in \mathcal{H}_n$, then
$\ket{v}^{\wedge p} \in \mathcal{H}_{p n}$. -/
theorem isNParticleState_fockWedgePow (p : ℕ) {l n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) : IsNParticleState (p * n) (fockWedgePow p v) := by
  induction p with
  | zero =>
    rw [fockWedgePow_zero]; refine isNParticleState_fockCast (Nat.zero_mul l).symm ?_
    rw [zero_mul, fockVacuum_def]; simp
  | succ p ih =>
    rw [fockWedgePow_succ]
    have h := isNParticleState_fockCast (Nat.succ_mul p l).symm (isNParticleState_fockWedge ih hv)
    rwa [← Nat.succ_mul] at h

/-- Squared norm of $\ket{v}^{\wedge p}$ equals $\|v\|^{2p}$. -/
@[simp] theorem fockNormSq_fockWedgePow (p : ℕ) {l : ℕ} (v : FockSpace l) :
    fockNormSq (fockWedgePow p v) = fockNormSq v ^ p := by
  induction p with
  | zero =>
    rw [fockWedgePow_zero, fockNormSq_fockCast, pow_zero, fockNormSq_def,
      show (Finset.univ : Finset (Finset (Fin 0))) = {∅} from by
        ext S; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty S),
          fun _ ↦ Finset.mem_univ S⟩, Finset.sum_singleton, fockVacuum_apply]; simp
  | succ p ih => rw [fockWedgePow_succ, fockNormSq_fockCast, fockNormSq_fockWedge, ih, pow_succ]

end FockWedge

/-! ### 2. Twisted purity generating function, exponential formula, and multiplicativity -/

section GeneratingFunctionAndMultiplicativity

/-- Left-subsystem Plücker operator $\Omega_1 = \sum_{r=1}^{l_1} \psi_r \otimes \psi^\dagger_r$
acting on `TwoCopyFock (l₁ + l₂)`. -/
def pluckerOpLeft (l₁ l₂ : ℕ) : TwoCopyFock (l₁ + l₂) →ₗ[ℂ] TwoCopyFock (l₁ + l₂) :=
  ∑ i : Fin l₁, tensorLiftOp (annih (Fin.castAdd l₂ i)) (create (Fin.castAdd l₂ i))

theorem pluckerOpLeft_def (l₁ l₂ : ℕ) : pluckerOpLeft l₁ l₂ =
    ∑ i : Fin l₁, tensorLiftOp (annih (Fin.castAdd l₂ i)) (create (Fin.castAdd l₂ i)) := by rfl

/-- Right-subsystem Plücker operator $\Omega_2 = \sum_{r=l_1+1}^{l_1+l_2} \psi_r \otimes
\psi^\dagger_r$ acting on `TwoCopyFock (l₁ + l₂)`. -/
def pluckerOpRight (l₁ l₂ : ℕ) : TwoCopyFock (l₁ + l₂) →ₗ[ℂ] TwoCopyFock (l₁ + l₂) :=
  ∑ j : Fin l₂, tensorLiftOp (annih (Fin.natAdd l₁ j)) (create (Fin.natAdd l₁ j))

theorem pluckerOpRight_def (l₁ l₂ : ℕ) : pluckerOpRight l₁ l₂ =
    ∑ j : Fin l₂, tensorLiftOp (annih (Fin.natAdd l₁ j)) (create (Fin.natAdd l₁ j)) := by rfl

/-- Subsystem decomposition $\Omega = \Omega_1 + \Omega_2$ (line 601). -/
theorem pluckerOp_eq_add_left_right (l₁ l₂ : ℕ) :
    pluckerOp (l₁ + l₂) = pluckerOpLeft l₁ l₂ + pluckerOpRight l₁ l₂ := by
  rw [pluckerOp_def, pluckerOpLeft_def, pluckerOpRight_def, Fin.sum_univ_add]

/-- Commutativity $[\Omega_1, \Omega_2] = 0$ of subsystem Plücker operators (line 601). -/
theorem pluckerOpLeft_comm_right (l₁ l₂ : ℕ) :
    Commute (pluckerOpLeft l₁ l₂) (pluckerOpRight l₁ l₂) := by
  rw [pluckerOpLeft_def, pluckerOpRight_def]
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    pluckerOp_summand_comm (Fin.castAdd l₂ i) (Fin.natAdd l₁ j)

/-- The twisted purity generating function
$Z(\ket{v}, \beta) = \sum_{k=0}^l \omega_k(\ket{v}) \beta^{2k}$
(Eq. (36)). -/
noncomputable def purityGenFunc {l : ℕ} (v : FockSpace l) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (l + 1), twistedPurity k v * β ^ (2 * k)

theorem purityGenFunc_def {l : ℕ} (v : FockSpace l) (β : ℝ) :
    purityGenFunc v β = ∑ k ∈ Finset.range (l + 1), twistedPurity k v * β ^ (2 * k) := by rfl

/-- Powers of the Plücker operator vanish above the mode count: $\Omega^k = 0$ for $k > l$. -/
theorem pluckerOp_pow_eq_zero_of_lt {l k : ℕ} (hk : l < k) : pluckerOp l ^ k = 0 := by
  rw [pluckerOp_pow_eq_sum_monomials,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty, smul_zero]

/-- Twisted purity $\omega_k(\ket{v})$ vanishes for $k > l$. -/
theorem twistedPurity_eq_zero_of_lt {l k : ℕ} (hk : l < k) (v : FockSpace l) :
    twistedPurity k v = 0 := by
  rw [twistedPurity_def, pluckerOp_pow_eq_zero_of_lt hk]; simp

/-- Finite-series exponential operator
$\exp(\beta \Omega) = \sum_{k=0}^l \frac{\beta^k}{k!} \Omega^k$ on `TwoCopyFock l`. -/
noncomputable def expPluckerOp (l : ℕ) (β : ℝ) : TwoCopyFock l →ₗ[ℂ] TwoCopyFock l :=
  ∑ k ∈ Finset.range (l + 1), (((β : ℂ) ^ k / (k.factorial : ℂ)) • (pluckerOp l ^ k))

theorem expPluckerOp_def (l : ℕ) (β : ℝ) :
    expPluckerOp l β =
      ∑ k ∈ Finset.range (l + 1), (((β : ℂ) ^ k / (k.factorial : ℂ)) • (pluckerOp l ^ k)) := by
  rfl

/-- `expPluckerOp l β` coincides with the Banach-algebra exponential `NormedSpace.exp` of
$\beta \Omega$ in `TwoCopyFock l →L[ℂ] TwoCopyFock l`. -/
theorem expPluckerOp_eq_normedSpace_exp (l : ℕ) (β : ℝ) :
    Module.End.toContinuousLinearMap (TwoCopyFock l) (expPluckerOp l β) =
      NormedSpace.exp ((β : ℂ) •
        Module.End.toContinuousLinearMap (TwoCopyFock l) (pluckerOp l)) := by
  set T : TwoCopyFock l →L[ℂ] TwoCopyFock l :=
    Module.End.toContinuousLinearMap (TwoCopyFock l) (pluckerOp l)
  have hnilp : ∀ k, l < k → ((β : ℂ) • T) ^ k = 0 := fun k hk ↦ by
    rw [smul_pow, show T ^ k = 0 from by
      change (Module.End.toContinuousLinearMap (TwoCopyFock l)) (pluckerOp l) ^ k = 0
      rw [← map_pow, pluckerOp_pow_eq_zero_of_lt hk, map_zero], smul_zero]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; dsimp only
  rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [hnilp k (Nat.lt_of_succ_le hk), smul_zero]), expPluckerOp_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, map_pow, smul_pow, smul_smul, div_eq_inv_mul]

private lemma pluckerComponent_eq_zero_of_card_ne {l n k : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) {A : Finset (Fin l)} (B : Finset (Fin l)) (hA : A.card + k ≠ n) :
    pluckerComponent k v A B = 0 := by
  rw [pluckerComponent_def]
  refine Finset.sum_eq_zero fun R hR ↦ ?_
  have hdisj : Disjoint A R := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp hR).1).2.symm
  have hvAR : v (A ∪ R) = 0 := by
    by_contra hne
    have hc := (isNParticleState_iff n v).mp hv (A ∪ R) hne
    rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hR).2] at hc; exact hA hc
  rw [hvAR]; ring

/-- Support of $\Omega^k (\ket{v} \otimes \ket{v})$ for an $n$-fermion state lies in the
$(n - k, n + k)$ particle-number sector. -/
theorem pluckerOp_pow_twoCopyState_eq_zero_of_card_ne {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) {A B : Finset (Fin l)} (hA : A.card + k ≠ n) :
    ((pluckerOp l ^ k) (twoCopyState v v)) (A, B) = 0 := by
  rw [pluckerOp_pow_twoCopyState_apply, pluckerComponent_eq_zero_of_card_ne hv B hA, mul_zero]

/-- Exponential representation of the generating function (Eq. (37)):
$Z(\ket{v}, \beta) = \|\exp(\beta \Omega)(\ket{v} \otimes \ket{v})\|^2$ for any
$n$-fermion state $\ket{v}$. -/
theorem purityGenFunc_eq_twoCopyNormSq_expPluckerOp {l n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (β : ℝ) :
    purityGenFunc v β = twoCopyNormSq (expPluckerOp l β (twoCopyState v v)) := by
  have h_orth : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      twoCopyInner
        ((((β : ℂ) ^ k₁ / (k₁.factorial : ℂ)) • (pluckerOp l ^ k₁)) (twoCopyState v v))
        ((((β : ℂ) ^ k₂ / (k₂.factorial : ℂ)) • (pluckerOp l ^ k₂)) (twoCopyState v v)) = 0 := by
    intro k₁ k₂ hne; rw [twoCopyInner_eq_sum_sum]
    refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun B _ ↦ ?_
    by_cases h1 : A.card + k₁ = n
    · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        pluckerOp_pow_twoCopyState_eq_zero_of_card_ne hv (by omega : A.card + k₂ ≠ n), mul_zero]
    · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        pluckerOp_pow_twoCopyState_eq_zero_of_card_ne hv h1, mul_zero, star_zero, zero_mul]
  have h_inner : twoCopyInner (expPluckerOp l β (twoCopyState v v))
      (expPluckerOp l β (twoCopyState v v)) = (purityGenFunc v β : ℂ) := by
    rw [expPluckerOp_def, LinearMap.sum_apply, twoCopyInner_sum_left]
    simp_rw [twoCopyInner_sum_right]
    have hdiag : ∀ k ∈ Finset.range (l + 1),
        (∑ j ∈ Finset.range (l + 1),
          twoCopyInner
            ((((β : ℂ) ^ k / (k.factorial : ℂ)) • (pluckerOp l ^ k)) (twoCopyState v v))
            ((((β : ℂ) ^ j / (j.factorial : ℂ)) • (pluckerOp l ^ j)) (twoCopyState v v))) =
        ((twistedPurity k v * β ^ (2 * k) : ℝ) : ℂ) := fun k hk ↦ by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ h_orth k j hjk.symm) (fun h ↦ False.elim (h hk)),
        twoCopyInner_self_eq_twoCopyNormSq]
      congr 1
      rw [show (((β : ℂ) ^ k / (k.factorial : ℂ)) • (pluckerOp l ^ k)) (twoCopyState v v) =
          ((β : ℂ) ^ k) • ((1 / (k.factorial : ℂ)) • ((pluckerOp l ^ k) (twoCopyState v v))) by
            simp only [LinearMap.smul_apply, smul_smul, div_eq_mul_inv, one_mul],
        twoCopyNormSq_smul, ← twistedPurity_def, mul_comm, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
    rw [Finset.sum_congr rfl hdiag, purityGenFunc_def, Complex.ofReal_sum]
  rw [twoCopyInner_self_eq_twoCopyNormSq] at h_inner
  exact (Complex.ofReal_injective h_inner).symm

/-- Factorization of generalized Plücker components on a subsystem wedge product of
definite-particle-number states: for fixed `(A₁, A₂)` and `(B₁, B₂)`, the transfer orders
`k₁ = n₁ - |A₁|` and `k₂ = n₂ - |A₂|` are uniquely determined, so the subsystem sign factors out
of the sum over `R = R₁ ⊔ R₂`. -/
theorem pluckerComponent_fockWedge {l₁ l₂ n₁ n₂ k : ℕ} {v₁ : FockSpace l₁} {v₂ : FockSpace l₂}
    (hv₁ : IsNParticleState n₁ v₁) (hv₂ : IsNParticleState n₂ v₂)
    (A₁ B₁ : Finset (Fin l₁)) (A₂ B₂ : Finset (Fin l₂)) :
    pluckerComponent k (fockWedge v₁ v₂) (joinModes A₁ A₂) (joinModes B₁ B₂) =
      if A₁.card ≤ n₁ ∧ A₂.card ≤ n₂ ∧ (n₁ - A₁.card) + (n₂ - A₂.card) = k then
        ((-1 : ℤ) ^ ((A₂.card + (B₂.card - (n₂ - A₂.card))) * (n₁ - A₁.card)) : ℂ) *
          pluckerComponent (n₁ - A₁.card) v₁ A₁ B₁ *
          pluckerComponent (n₂ - A₂.card) v₂ A₂ B₂
      else 0 := by
  classical
  set k₁ := n₁ - A₁.card; set k₂ := n₂ - A₂.card
  rw [pluckerComponent_def, joinModes_sdiff]
  have hterm_nz : ∀ R ∈ (joinModes (B₁ \ A₁) (B₂ \ A₂)).powersetCard k,
      fockWedge v₁ v₂ (joinModes A₁ A₂ ∪ R) ≠ 0 →
      A₁.card + (leftModes R).card = n₁ ∧ A₂.card + (rightModes R).card = n₂ := by
    intro R hR hne
    have hsub := (Finset.mem_powersetCard.mp hR).1
    rw [← joinModes_leftModes_rightModes R, joinModes_subset_iff] at hsub
    rw [← joinModes_leftModes_rightModes R, joinModes_union, fockWedge_joinModes] at hne
    have hc1 := (isNParticleState_iff n₁ v₁).mp hv₁ _ (left_ne_zero_of_mul hne)
    have hc2 := (isNParticleState_iff n₂ v₂).mp hv₂ _ (right_ne_zero_of_mul hne)
    rw [Finset.card_union_of_disjoint (Finset.subset_sdiff.mp hsub.1).2.symm] at hc1
    rw [Finset.card_union_of_disjoint (Finset.subset_sdiff.mp hsub.2).2.symm] at hc2
    exact ⟨hc1, hc2⟩
  split_ifs with hcond
  · rcases hcond with ⟨hA₁, hA₂, hksum⟩
    have hsplit : ((joinModes (B₁ \ A₁) (B₂ \ A₂)).powersetCard k).filter
        (fun R ↦ (leftModes R).card = k₁ ∧ (rightModes R).card = k₂) =
      ((B₁ \ A₁).powersetCard k₁ ×ˢ (B₂ \ A₂).powersetCard k₂).map
        (finsetSplitEquiv l₁ l₂).symm.toEmbedding := by
      ext R; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_map,
        Finset.mem_product, Equiv.toEmbedding_apply]
      refine ⟨fun ⟨⟨hRsub, _⟩, hc1, hc2⟩ ↦ ?_, fun ⟨⟨R₁, R₂⟩, ⟨⟨hR₁, hc1⟩, ⟨hR₂, hc2⟩⟩, hR⟩ ↦ ?_⟩
      · rw [← joinModes_leftModes_rightModes R, joinModes_subset_iff] at hRsub
        exact ⟨(leftModes R, rightModes R), ⟨⟨hRsub.1, hc1⟩, ⟨hRsub.2, hc2⟩⟩,
          joinModes_leftModes_rightModes R⟩
      · subst hR; rw [finsetSplitEquiv_symm_apply]
        exact ⟨⟨joinModes_subset_iff.mpr ⟨hR₁, hR₂⟩, by rw [card_joinModes, hc1, hc2, hksum]⟩,
          by simpa using hc1, by simpa using hc2⟩
    have hfilt := (Finset.sum_filter_of_ne (s := (joinModes (B₁ \ A₁) (B₂ \ A₂)).powersetCard k)
      (p := fun R ↦ (leftModes R).card = k₁ ∧ (rightModes R).card = k₂)
      (f := fun R ↦ (shuffleSign (joinModes A₁ A₂) R : ℂ) *
        (shuffleSign (joinModes B₁ B₂ \ R) R : ℂ) *
        fockWedge v₁ v₂ (joinModes A₁ A₂ ∪ R) * fockWedge v₁ v₂ (joinModes B₁ B₂ \ R))
      fun R hR hne ↦ by
        have ⟨hc1, hc2⟩ := hterm_nz R hR (fun h ↦ hne (by rw [h]; ring))
        exact ⟨by omega, by omega⟩).symm
    rw [hfilt, hsplit, Finset.sum_map, Finset.sum_product, pluckerComponent_def,
      pluckerComponent_def, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R₁ hR₁ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R₂ hR₂ ↦ ?_
    have hR₁c : R₁.card = k₁ := (Finset.mem_powersetCard.mp hR₁).2
    have hR₂s : R₂ ⊆ B₂ := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp hR₂).1).1
    have hR₂c : R₂.card = k₂ := (Finset.mem_powersetCard.mp hR₂).2
    simp only [Equiv.toEmbedding_apply, finsetSplitEquiv_symm_apply, joinModes_sdiff,
      joinModes_union, fockWedge_joinModes, shuffleSign_joinModes,
      Finset.card_sdiff_of_subset hR₂s, hR₁c, hR₂c]
    push_cast; rw [add_mul, pow_add]; ring
  · refine Finset.sum_eq_zero fun R hR ↦ ?_
    by_cases hnz : fockWedge v₁ v₂ (joinModes A₁ A₂ ∪ R) = 0
    · rw [hnz]; ring
    · have ⟨hc1, hc2⟩ := hterm_nz R hR hnz; have htot := card_leftModes_add_rightModes R
      rw [(Finset.mem_powersetCard.mp hR).2] at htot
      exact False.elim (hcond ⟨by omega, by omega, by omega⟩)

/-- Convolution formula for twisted purities of a subsystem wedge product:
$\omega_k(\ket{v_1} \wedge \ket{v_2}) = \sum_{k_1 + k_2 = k} \omega_{k_1}(\ket{v_1})
\omega_{k_2}(\ket{v_2})$. -/
theorem twistedPurity_fockWedge {l₁ l₂ n₁ n₂ : ℕ} {v₁ : FockSpace l₁} {v₂ : FockSpace l₂}
    (hv₁ : IsNParticleState n₁ v₁) (hv₂ : IsNParticleState n₂ v₂) (k : ℕ) :
    twistedPurity k (fockWedge v₁ v₂) =
      ∑ p ∈ Finset.antidiagonal k, twistedPurity p.1 v₁ * twistedPurity p.2 v₂ := by
  classical
  rw [twistedPurity_eq_sum_pluckerComponent]
  have hreindex :
      (∑ A : Finset (Fin (l₁ + l₂)), ∑ B : Finset (Fin (l₁ + l₂)),
        ‖pluckerComponent k (fockWedge v₁ v₂) A B‖ ^ 2) =
      ∑ A₁ : Finset (Fin l₁), ∑ A₂ : Finset (Fin l₂),
        ∑ B₁ : Finset (Fin l₁), ∑ B₂ : Finset (Fin l₂),
          ‖pluckerComponent k (fockWedge v₁ v₂) (joinModes A₁ A₂) (joinModes B₁ B₂)‖ ^ 2 := by
    rw [Fintype.sum_equiv (finsetSplitEquiv l₁ l₂) _
      (fun p ↦ ∑ B : Finset (Fin (l₁ + l₂)),
        ‖pluckerComponent k (fockWedge v₁ v₂) (joinModes p.1 p.2) B‖ ^ 2)
      (fun A ↦ by simp [finsetSplitEquiv_apply]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_congr rfl fun A₂ _ ↦ ?_
    rw [Fintype.sum_equiv (finsetSplitEquiv l₁ l₂) _
      (fun p ↦ ‖pluckerComponent k (fockWedge v₁ v₂) (joinModes A₁ A₂) (joinModes p.1 p.2)‖ ^ 2)
      (fun B ↦ by simp [finsetSplitEquiv_apply]), Fintype.sum_prod_type]
  have hrhs : (∑ p ∈ Finset.antidiagonal k, twistedPurity p.1 v₁ * twistedPurity p.2 v₂) =
      ∑ A₁ : Finset (Fin l₁), ∑ A₂ : Finset (Fin l₂),
        ∑ B₁ : Finset (Fin l₁), ∑ B₂ : Finset (Fin l₂),
          ∑ p ∈ Finset.antidiagonal k,
            ‖pluckerComponent p.1 v₁ A₁ B₁‖ ^ 2 * ‖pluckerComponent p.2 v₂ A₂ B₂‖ ^ 2 := by
    simp_rw [twistedPurity_eq_sum_pluckerComponent, Finset.sum_mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A₂ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B₁ _ ↦ Finset.sum_comm
  rw [hreindex, hrhs]
  refine Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_congr rfl fun A₂ _ ↦
    Finset.sum_congr rfl fun B₁ _ ↦ Finset.sum_congr rfl fun B₂ _ ↦ ?_
  rw [pluckerComponent_fockWedge hv₁ hv₂ A₁ B₁ A₂ B₂]
  split_ifs with hcond
  · rcases hcond with ⟨hA₁, hA₂, hksum⟩
    rw [Finset.sum_eq_single (n₁ - A₁.card, n₂ - A₂.card)]
    · rw [norm_mul, norm_mul, norm_pow, Int.cast_neg, Int.cast_one, norm_neg, norm_one,
        one_pow, one_mul, mul_pow]
    · intro p _ hp
      by_cases h1 : A₁.card + p.1 = n₁
      · rw [pluckerComponent_eq_zero_of_card_ne hv₂ B₂
          (fun h2 ↦ hp (Prod.ext (by omega) (by omega)))]; simp
      · rw [pluckerComponent_eq_zero_of_card_ne hv₁ B₁ h1]; simp
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hksum))
  · rw [norm_zero, zero_pow (by decide)]
    exact (Finset.sum_eq_zero fun p hp ↦ by
      have hpsum := Finset.mem_antidiagonal.mp hp
      by_cases h1 : A₁.card + p.1 = n₁
      · rw [pluckerComponent_eq_zero_of_card_ne hv₂ B₂
          (fun h2 ↦ hcond ⟨by omega, by omega, by omega⟩)]; simp
      · rw [pluckerComponent_eq_zero_of_card_ne hv₁ B₁ h1]; simp).symm

/-- Exact multiplicativity of the twisted purity generating function (Eq. (38)):
$Z(\ket{v_1} \wedge \ket{v_2}, \beta) = Z(\ket{v_1}, \beta)\, Z(\ket{v_2}, \beta)$ for states of
definite particle number. -/
theorem purityGenFunc_fockWedge {l₁ l₂ n₁ n₂ : ℕ} {v₁ : FockSpace l₁} {v₂ : FockSpace l₂}
    (hv₁ : IsNParticleState n₁ v₁) (hv₂ : IsNParticleState n₂ v₂) (β : ℝ) :
    purityGenFunc (fockWedge v₁ v₂) β = purityGenFunc v₁ β * purityGenFunc v₂ β := by
  rw [purityGenFunc_def, purityGenFunc_def, purityGenFunc_def, Finset.sum_mul_sum]
  simp_rw [twistedPurity_fockWedge hv₁ hv₂, Finset.sum_mul]
  rw [← Finset.sum_product']
  trans (∑ x ∈ (Finset.range (l₁ + l₂ + 1)).sigma Finset.antidiagonal,
      twistedPurity x.2.1 v₁ * twistedPurity x.2.2 v₂ * β ^ (2 * x.1))
  · rw [Finset.sum_sigma]
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (x.2.1, x.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, k₁, k₂⟩ _ hne
    have h1 : k₁ ≤ l₁ := by
      by_contra hlt
      exact hne (by rw [twistedPurity_eq_zero_of_lt (not_le.mp hlt) v₁, zero_mul, zero_mul])
    have h2 : k₂ ≤ l₂ := by
      by_contra hlt
      exact hne (by rw [twistedPurity_eq_zero_of_lt (not_le.mp hlt) v₂, mul_zero, zero_mul])
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩
  · rintro ⟨k, k₁, k₂⟩ hx₁ _ ⟨k', k₁', k₂'⟩ hx₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    obtain rfl : k = k' := hx₁.2.symm.trans hx₂.2; rfl
  · rintro ⟨k₁, k₂⟩ hmem hne
    rcases Finset.mem_product.mp hmem with ⟨hk₁, hk₂⟩; rw [Finset.mem_range] at hk₁ hk₂
    refine ⟨⟨k₁ + k₂, (k₁, k₂)⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_antidiagonal.mpr rfl⟩,
      fun h0 ↦ hne (by rw [← h0, mul_add, pow_add]; ring), rfl⟩
  · rintro ⟨k, k₁, k₂⟩ hx _
    rw [← Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2, mul_add, pow_add]; ring

/-- Multiplicativity for iterated $p$-fold wedge powers:
$Z(\ket{v}^{\wedge p}, \beta) = Z(\ket{v}, \beta)^p$. -/
theorem purityGenFunc_fockWedgePow (p : ℕ) {l n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (β : ℝ) :
    purityGenFunc (fockWedgePow p v) β = purityGenFunc v β ^ p := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (u : FockSpace a),
      purityGenFunc (fockCast h u) β = purityGenFunc u β := fun h u ↦ by subst h; simp
  induction p with
  | zero =>
    rw [fockWedgePow_zero, hcast, pow_zero, purityGenFunc_def]
    have h1 : fockNormSq (fockVacuum 0) = 1 := by
      have := fockNormSq_fockWedgePow 0 v; rwa [fockWedgePow_zero, fockNormSq_fockCast] at this
    simp [h1]
  | succ p ih =>
    rw [fockWedgePow_succ, hcast, purityGenFunc_fockWedge (isNParticleState_fockWedgePow p hv) hv,
      ih, pow_succ]

end GeneratingFunctionAndMultiplicativity

/-! ### 3. Bell-like 4-mode fermionic state $\ket{\varphi}$ and its $p$-fold wedge power -/

section BellLikeState

/-- The 4-mode 2-fermion Bell-like state
$\ket{\varphi} = \frac{1}{\sqrt{2}}(\ket{0,1} + \ket{2,3})$ (Eq. (35), line 594). -/
noncomputable def bellLikeState : FockSpace 4 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis ({0, 1} : Finset (Fin 4)) + fockBasis {2, 3})

theorem bellLikeState_def :
    bellLikeState =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (fockBasis ({0, 1} : Finset (Fin 4)) + fockBasis {2, 3}) := by rfl

@[simp] theorem bellLikeState_apply (S : Finset (Fin 4)) :
    bellLikeState S =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if S = {0, 1} then 1 else 0) + (if S = {2, 3} then 1 else 0)) := by
  simp only [bellLikeState_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, fockBasis_apply]

/-- `bellLikeState` lies in the 2-fermion sector $\mathcal{H}_{4, 2}$. -/
theorem isNParticleState_bellLikeState : IsNParticleState 2 bellLikeState := by
  rw [isNParticleState_iff]; intro S hS; rw [bellLikeState_apply] at hS
  by_cases h1 : S = {0, 1}
  · subst h1; decide
  · by_cases h2 : S = {2, 3}
    · subst h2; decide
    · simp [h1, h2] at hS

/-- `bellLikeState` is unit-normalized: $\|\ket{\varphi}\|^2 = 1$. -/
@[simp] theorem fockNormSq_bellLikeState : fockNormSq bellLikeState = 1 := by
  rw [fockNormSq_def, ← Finset.sum_subset
    (Finset.subset_univ ({({0, 1} : Finset (Fin 4)), {2, 3}}))
    (fun S _ hS ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS; simp [hS.1, hS.2])]
  have hne : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  rw [Finset.sum_pair hne, bellLikeState_apply, bellLikeState_apply]
  simp only [ite_true, hne, hne.symm, ite_false, add_zero, zero_add, mul_one,
    Complex.normSq_ofReal, one_div]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  linarith

private def bellUnnorm : FockSpace 4 := fockBasis ({0, 1} : Finset (Fin 4)) + fockBasis {2, 3}

private lemma bellUnnorm_apply (S : Finset (Fin 4)) :
    bellUnnorm S = ((if S = {0, 1} then (1 : ℤ) else 0) + (if S = {2, 3} then 1 else 0) : ℤ) := by
  simp [bellUnnorm, fockBasis_apply]

private lemma bellUnnorm_eq_zero_of_ne {S : Finset (Fin 4)}
    (h1 : S ≠ {0, 1}) (h2 : S ≠ {2, 3}) : bellUnnorm S = 0 := by
  rw [bellUnnorm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]; simp

private lemma norm_inv_sqrt_two_pow_four : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 4 = (1 / 4 : ℝ) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num

private lemma pluckerComponent_bellUnnorm_int (k : ℕ) (A B : Finset (Fin 4)) (s : ℤ)
    (hs : ∑ R ∈ (B \ A).powersetCard k,
      (-1 : ℤ) ^ ((A ×ˢ R).filter (fun p ↦ p.2 < p.1)).card *
      (-1 : ℤ) ^ (((B \ R) ×ˢ R).filter (fun p ↦ p.2 < p.1)).card *
      ((if A ∪ R = {0, 1} then 1 else 0) + (if A ∪ R = {2, 3} then 1 else 0)) *
      ((if B \ R = {0, 1} then 1 else 0) + (if B \ R = {2, 3} then 1 else 0)) = s) :
    pluckerComponent k bellUnnorm A B = (s : ℂ) := by
  rw [pluckerComponent_def, ← hs, Int.cast_sum]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [shuffleSign_def, shuffleSign_def, inversions_def, inversions_def, bellUnnorm_apply,
    bellUnnorm_apply]; push_cast; rfl

private lemma bellUnnorm_mem_pair {S : Finset (Fin 4)} (h : bellUnnorm S ≠ 0) :
    S = {0, 1} ∨ S = {2, 3} := by
  by_contra hc; push Not at hc; exact h (bellUnnorm_eq_zero_of_ne hc.1 hc.2)

private lemma pluckerComponent_bellUnnorm_one_norm_sq (A B : Finset (Fin 4)) :
    ‖pluckerComponent 1 bellUnnorm A B‖ ^ 2 =
      if (A, B) ∈ ({({0}, {1, 2, 3}), ({1}, {0, 2, 3}), ({2}, {0, 1, 3}), ({3}, {0, 1, 2})} :
          Finset (Finset (Fin 4) × Finset (Fin 4))) then 1 else 0 := by
  by_cases hmem : (A, B) ∈ ({({0}, {1, 2, 3}), ({1}, {0, 2, 3}), ({2}, {0, 1, 3}),
      ({3}, {0, 1, 2})} : Finset (Finset (Fin 4) × Finset (Fin 4)))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [rw [pluckerComponent_bellUnnorm_int 1 {0} {1, 2, 3} 1 (by decide)];
       rw [pluckerComponent_bellUnnorm_int 1 {1} {0, 2, 3} (-1) (by decide)];
       rw [pluckerComponent_bellUnnorm_int 1 {2} {0, 1, 3} 1 (by decide)];
       rw [pluckerComponent_bellUnnorm_int 1 {3} {0, 1, 2} (-1) (by decide)]] <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, show pluckerComponent 1 bellUnnorm A B = 0 by
      rw [pluckerComponent_def]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hR).2
      obtain ⟨hrB, hrA⟩ := Finset.mem_sdiff.mp
        ((Finset.mem_powersetCard.mp hR).1 (Finset.mem_singleton_self r))
      by_cases h1 : bellUnnorm (A ∪ {r}) = 0
      · rw [h1]; ring
      by_cases h2 : bellUnnorm (B \ {r}) = 0
      · rw [h2]; ring
      have hA : A = (A ∪ {r}) \ {r} :=
        (Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hrA)).symm
      have hB : B = (B \ {r}) ∪ {r} :=
        (Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hrB)).symm
      have hrm : r ∈ A ∪ {r} := Finset.mem_union_right _ (Finset.mem_singleton_self r)
      have hrn : r ∉ B \ {r} := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self r)
      exfalso; rcases bellUnnorm_mem_pair h1 with hA1 | hA1 <;>
        rcases bellUnnorm_mem_pair h2 with hB1 | hB1
      · exact hrn (hB1 ▸ hA1 ▸ hrm)
      · rw [hA1] at hA hrm; rw [hB1] at hB; subst hA hB
        fin_cases r <;> [exact hmem (by decide); exact hmem (by decide);
          exact absurd hrm (by decide); exact absurd hrm (by decide)]
      · rw [hA1] at hA hrm; rw [hB1] at hB; subst hA hB
        fin_cases r <;> [exact absurd hrm (by decide); exact absurd hrm (by decide);
          exact hmem (by decide); exact hmem (by decide)]
      · exact hrn (hB1 ▸ hA1 ▸ hrm)]; simp

private lemma pluckerComponent_bellUnnorm_two_norm_sq (A B : Finset (Fin 4)) :
    ‖pluckerComponent 2 bellUnnorm A B‖ ^ 2 = if A = ∅ ∧ B = Finset.univ then 4 else 0 := by
  by_cases hAB : A = ∅ ∧ B = Finset.univ
  · rcases hAB with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
      pluckerComponent_bellUnnorm_int 2 ∅ Finset.univ 2 (by decide)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAB, show pluckerComponent 2 bellUnnorm A B = 0 by
      rw [pluckerComponent_def]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hR
      have ⟨hRB, hRA⟩ := Finset.subset_sdiff.mp hsub
      by_cases h1 : bellUnnorm (A ∪ R) = 0
      · rw [h1]; ring
      by_cases h2 : bellUnnorm (B \ R) = 0
      · rw [h2]; ring
      have hc1 : (A ∪ R).card = 2 := by
        rcases bellUnnorm_mem_pair h1 with h | h <;> rw [h] <;> decide
      have hc2 : (B \ R).card = 2 := by
        rcases bellUnnorm_mem_pair h2 with h | h <;> rw [h] <;> decide
      rw [Finset.card_union_of_disjoint hRA.symm, hcard] at hc1
      have hBc : B.card = 4 := by have := Finset.card_sdiff_add_card_eq_card hRB; omega
      exact False.elim (hAB ⟨Finset.card_eq_zero.mp (by omega),
        Finset.eq_univ_of_card B (by simpa using hBc)⟩)]; simp

theorem twistedPurity_bellLikeState_zero : twistedPurity 0 bellLikeState = 1 :=
  twistedPurity_zero_of_norm_one fockNormSq_bellLikeState

@[simp] theorem twistedPurity_bellLikeState_one : twistedPurity 1 bellLikeState = 1 := by
  have hsm : bellLikeState = ((1 / Real.sqrt 2 : ℝ) : ℂ) • bellUnnorm := rfl
  rw [hsm, twistedPurity_smul, norm_inv_sqrt_two_pow_four, twistedPurity_eq_sum_pluckerComponent]
  simp_rw [pluckerComponent_bellUnnorm_one_norm_sq]
  rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    show ({({0}, {1, 2, 3}), ({1}, {0, 2, 3}), ({2}, {0, 1, 3}), ({3}, {0, 1, 2})} :
      Finset (Finset (Fin 4) × Finset (Fin 4))).card = 4 by decide]; norm_num

@[simp] theorem twistedPurity_bellLikeState_two : twistedPurity 2 bellLikeState = 1 := by
  have hsm : bellLikeState = ((1 / Real.sqrt 2 : ℝ) : ℂ) • bellUnnorm := rfl
  rw [hsm, twistedPurity_smul, norm_inv_sqrt_two_pow_four, twistedPurity_eq_sum_pluckerComponent]
  simp_rw [pluckerComponent_bellUnnorm_two_norm_sq]
  rw [Finset.sum_eq_single (∅ : Finset (Fin 4))
      (fun A _ hA ↦ Finset.sum_eq_zero fun B _ ↦ by simp [hA])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single (Finset.univ : Finset (Fin 4))
      (fun B _ hB ↦ by simp [hB]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]; norm_num

theorem twistedPurity_bellLikeState_eq_zero_of_gt_two {k : ℕ} (hk : 2 < k) :
    twistedPurity k bellLikeState = 0 :=
  (twistedPurity_eq_zero_iff isNParticleState_bellLikeState).mpr
    (inCorrelatedClass_of_gt hk isNParticleState_bellLikeState)

/-- Generating function of the 4-mode Bell-like state (line 610):
$Z(\ket{\varphi}, \beta) = 1 + \beta^2 + \beta^4$. -/
theorem purityGenFunc_bellLikeState (β : ℝ) :
    purityGenFunc bellLikeState β = 1 + β ^ 2 + β ^ 4 := by
  rw [purityGenFunc_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    twistedPurity_bellLikeState_zero, twistedPurity_bellLikeState_one,
    twistedPurity_bellLikeState_two,
    twistedPurity_bellLikeState_eq_zero_of_gt_two (k := 3) (by decide),
    twistedPurity_bellLikeState_eq_zero_of_gt_two (k := 4) (by decide)]; ring

/-- Generating function of the $p$-fold wedge power $\ket{\varphi}^{\wedge p}$ (Eq. (39)):
$Z(\ket{\varphi}^{\wedge p}, \beta) = (1 + \beta^2 + \beta^4)^p$. -/
theorem purityGenFunc_bellLikeState_pow (p : ℕ) (β : ℝ) :
    purityGenFunc (fockWedgePow p bellLikeState) β = (1 + β ^ 2 + β ^ 4) ^ p := by
  rw [purityGenFunc_fockWedgePow p isNParticleState_bellLikeState, purityGenFunc_bellLikeState]

/-- Explicit $l = 12$ ($p = 3$) expansion (line 614):
$Z(\ket{\varphi}^{\wedge 3}, \beta) = 1 + 3\beta^2 + 6\beta^4 + 7\beta^6 + 6\beta^8 + 3\beta^{10}
+ \beta^{12}$. -/
theorem purityGenFunc_bellLikeState_pow_three (β : ℝ) :
    purityGenFunc (fockWedgePow 3 bellLikeState) β =
      1 + 3 * β ^ 2 + 6 * β ^ 4 + 7 * β ^ 6 + 6 * β ^ 8 + 3 * β ^ 10 + β ^ 12 := by
  rw [purityGenFunc_bellLikeState_pow]; ring

/-- Every twisted purity $\omega_k(\ket{\varphi}^{\wedge p})$ is strictly positive for
$k \le 2 p$. -/
theorem twistedPurity_bellLikeState_pow_pos (p : ℕ) {k : ℕ} (hk : k ≤ 2 * p) :
    0 < twistedPurity k (fockWedgePow p bellLikeState) := by
  induction p generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [twistedPurity_zero, fockNormSq_fockWedgePow, pow_zero, one_pow]; norm_num
  | succ p ih =>
    rw [fockWedgePow_succ, twistedPurity_fockCast,
      twistedPurity_fockWedge (isNParticleState_fockWedgePow p isNParticleState_bellLikeState)
        isNParticleState_bellLikeState]
    rcases (if hle : k ≤ 2 * p then ⟨k, 0, add_zero k, hle, Nat.zero_le 2⟩
      else ⟨2 * p, k - 2 * p, by omega, le_rfl, by omega⟩ :
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧ k₁ ≤ 2 * p ∧ k₂ ≤ 2) with ⟨k₁, k₂, hsum, hk₁, hk₂⟩
    have hpos₂ : 0 < twistedPurity k₂ bellLikeState := by
      rcases (by omega : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2) with rfl | rfl | rfl
      · rw [twistedPurity_bellLikeState_zero]; norm_num
      · rw [twistedPurity_bellLikeState_one]; norm_num
      · rw [twistedPurity_bellLikeState_two]; norm_num
    exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (twistedPurity_nonneg _ _)
        (twistedPurity_nonneg _ _))
      ⟨(k₁, k₂), Finset.mem_antidiagonal.mpr hsum, mul_pos (ih hk₁) hpos₂⟩

/-- Disentangled tensor powers of Bell-like states leave every fixed correlated class
$\mathcal{G}_k$: $\ket{\varphi}^{\wedge p} \notin \mathcal{G}_k$ when $k \le 2 p$ (line 639). -/
theorem not_inCorrelatedClass_bellLikeState_pow (p k : ℕ) (hk : k ≤ 2 * p) :
    ¬ InCorrelatedClass k (p * 2) (fockWedgePow p bellLikeState) := by
  rw [← twistedPurity_eq_zero_iff
    (isNParticleState_fockWedgePow p isNParticleState_bellLikeState)]
  exact (twistedPurity_bellLikeState_pow_pos p hk).ne'

end BellLikeState

end Papers.arxiv_2309_07956
