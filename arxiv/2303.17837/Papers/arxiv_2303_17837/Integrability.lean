module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W J P van Tonder, J Links, "Supersymmetry
   and integrability for a class of XY central spin models", arXiv:2303.17837 (v1),
   https://arxiv.org/abs/2303.17837. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17837.GaudinAlgebra
public import Papers.arxiv_2303_17837.Supersymmetry

/-!
# Integrability, Conserved Operators $Q_j$, and Modified Operators $\tilde{Q}_j$

This module formalizes the remaining integrability results of Section 3 and the spin-$1/2$ bath
conserved-operator identities at the start of Section 4 from W. J. P. van Tonder and J. Links,
*"Supersymmetry and integrability for a class of $XY$ central spin models"*,
`arXiv:2303.17837v1`:

1. **Central-spin chiral projections $P_\pm = \frac{1}{2}(I \pm 2 S_0^z)$ and mutual commutativity
   $[Q_j, Q_k] = 0$** (Section 3, Eqs. (6)–(7), lines 175–181):
   `chiralProjMinus`, `chiralProjPlus`, `conservedQ_eq_conservedQExplicit`, and `comm_conservedQ`.
2. **Weighted sum decomposition $Q = \sum_{j=1}^L f_j^+ f_j^- Q_j$ and conservation under $H^2$**
   (Section 3, lines 183–186):
   `operatorQ_eq_sum_conservedQ`, `comm_operatorQ_conservedQ`, and
   `comm_hamiltonian_sq_conservedQ`.
3. **Modified conserved operators $\tilde{Q}_j$ for a spin-$1/2$ bath and simultaneous-eigenstate
   energy relation** (Section 4, Eq. (8), lines 190–199 and 293–304):
   `comm_modifiedConservedQ`, `comm_operatorQ_modifiedConservedQ`,
   `comm_hamiltonian_sq_modifiedConservedQ`, `modifiedConservedQ_eq_of_isSpinHalfBath`,
   `operatorQ_eq_sum_modifiedConservedQ`, `operatorQ_mul_of_modifiedConservedQ_eigenstate`, and
   `hamiltonian_sq_mul_of_modifiedConservedQ_eigenstate`.
-/

public section

namespace Papers.arxiv_2303_17837

open Complex BigOperators Finset

variable {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-! ## Section 3.3: Central-Spin Chiral Projections and $[Q_j, Q_k] = 0$ (Eqs. (6)–(7)) -/

/-- The central-spin chiral projection operator $P_- = \frac{1}{2}(I - 2 S_0^z)$ appearing in
Eq. (6) (Section 3). -/
noncomputable def chiralProjMinus (sys : CentralSpinSystem L A) : A :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : A) - (2 : ℂ) • sys.S0 .z)

/-- The central-spin chiral projection operator $P_+ = \frac{1}{2}(I + 2 S_0^z)$ appearing in
Eq. (6) (Section 3). -/
noncomputable def chiralProjPlus (sys : CentralSpinSystem L A) : A :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : A) + (2 : ℂ) • sys.S0 .z)

theorem chiralProjMinus_def (sys : CentralSpinSystem L A) :
    chiralProjMinus sys = ((1 / 2 : ℝ) : ℂ) • ((1 : A) - (2 : ℂ) • sys.S0 .z) := by rfl

theorem chiralProjPlus_def (sys : CentralSpinSystem L A) :
    chiralProjPlus sys = ((1 / 2 : ℝ) : ℂ) • ((1 : A) + (2 : ℂ) • sys.S0 .z) := by rfl

private theorem one_sub_add_one_add (Z : A) :
    ((1 : A) - Z) + ((1 : A) + Z) = (2 : ℂ) • (1 : A) := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  noncomm_ring

private theorem one_sub_sub_one_add (Z : A) :
    ((1 : A) - Z) - ((1 : A) + Z) = -((2 : ℂ) • Z) := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  noncomm_ring

private theorem one_sub_mul_self {Z : A} (hZ : Z * Z = 1) :
    ((1 : A) - Z) * ((1 : A) - Z) = (2 : ℂ) • ((1 : A) - Z) := by
  calc ((1 : A) - Z) * ((1 : A) - Z)
      = (1 : A) - Z - Z + Z * Z := by noncomm_ring
    _ = ((1 : A) - Z) + ((1 : A) - Z) := by rw [hZ]; noncomm_ring
    _ = (2 : ℂ) • ((1 : A) - Z) := by
          rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]

private theorem one_add_mul_self {Z : A} (hZ : Z * Z = 1) :
    ((1 : A) + Z) * ((1 : A) + Z) = (2 : ℂ) • ((1 : A) + Z) := by
  calc ((1 : A) + Z) * ((1 : A) + Z)
      = (1 : A) + Z + Z + Z * Z := by noncomm_ring
    _ = ((1 : A) + Z) + ((1 : A) + Z) := by rw [hZ]; abel
    _ = (2 : ℂ) • ((1 : A) + Z) := by
          rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]

omit [Algebra ℂ A] in
private theorem one_sub_mul_one_add {Z : A} (hZ : Z * Z = 1) :
    ((1 : A) - Z) * ((1 : A) + Z) = 0 := by
  calc ((1 : A) - Z) * ((1 : A) + Z)
      = (1 : A) - Z * Z := by noncomm_ring
    _ = 0 := by rw [hZ, sub_self]

omit [Algebra ℂ A] in
private theorem one_add_mul_one_sub {Z : A} (hZ : Z * Z = 1) :
    ((1 : A) + Z) * ((1 : A) - Z) = 0 := by
  calc ((1 : A) + Z) * ((1 : A) - Z)
      = (1 : A) - Z * Z := by noncomm_ring
    _ = 0 := by rw [hZ, sub_self]

/-- The chiral projections sum to the identity: $P_- + P_+ = I$. -/
theorem chiralProjMinus_add_chiralProjPlus (sys : CentralSpinSystem L A) :
    chiralProjMinus sys + chiralProjPlus sys = 1 := by
  rw [chiralProjMinus_def, chiralProjPlus_def, ← smul_add,
    one_sub_add_one_add ((2 : ℂ) • sys.S0 .z), smul_smul]
  push_cast
  norm_num

/-- The difference of the chiral projections is $-2 S_0^z$: $P_- - P_+ = -2 S_0^z$. -/
theorem chiralProjMinus_sub_chiralProjPlus (sys : CentralSpinSystem L A) :
    chiralProjMinus sys - chiralProjPlus sys = -((2 : ℂ) • sys.S0 .z) := by
  rw [chiralProjMinus_def, chiralProjPlus_def, ← smul_sub,
    one_sub_sub_one_add ((2 : ℂ) • sys.S0 .z), smul_neg, smul_smul]
  congr 1
  rw [smul_smul]
  congr 1
  push_cast
  norm_num

private theorem four_smul_S0_z_sq (sys : CentralSpinSystem L A) :
    ((2 : ℂ) • sys.S0 .z) * ((2 : ℂ) • sys.S0 .z) = 1 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, sys.S0_sq .z, smul_smul]
  push_cast
  norm_num

/-- Idempotency of $P_-$: $P_-^2 = P_-$. -/
theorem chiralProjMinus_mul_self (sys : CentralSpinSystem L A) :
    chiralProjMinus sys * chiralProjMinus sys = chiralProjMinus sys := by
  rw [chiralProjMinus_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_sub_mul_self (four_smul_S0_z_sq sys), smul_smul]
  congr 1
  push_cast
  norm_num

/-- Idempotency of $P_+$: $P_+^2 = P_+$. -/
theorem chiralProjPlus_mul_self (sys : CentralSpinSystem L A) :
    chiralProjPlus sys * chiralProjPlus sys = chiralProjPlus sys := by
  rw [chiralProjPlus_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_add_mul_self (four_smul_S0_z_sq sys), smul_smul]
  congr 1
  push_cast
  norm_num

/-- Orthogonality of $P_-$ and $P_+$: $P_- P_+ = 0$. -/
theorem chiralProjMinus_mul_chiralProjPlus (sys : CentralSpinSystem L A) :
    chiralProjMinus sys * chiralProjPlus sys = 0 := by
  rw [chiralProjMinus_def, chiralProjPlus_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_sub_mul_one_add (four_smul_S0_z_sq sys), smul_zero]

/-- Orthogonality of $P_+$ and $P_-$: $P_+ P_- = 0$. -/
theorem chiralProjPlus_mul_chiralProjMinus (sys : CentralSpinSystem L A) :
    chiralProjPlus sys * chiralProjMinus sys = 0 := by
  rw [chiralProjPlus_def, chiralProjMinus_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_add_mul_one_sub (four_smul_S0_z_sq sys), smul_zero]

/-- The conserved operator $Q_j$ written in terms of `chiralProjMinus` and `chiralProjPlus`
(Section 3, Eq. (6)). -/
theorem conservedQ_eq_chiralProj (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    conservedQ sys p j =
      chiralProjMinus sys * gaudinPlus sys p j + chiralProjPlus sys * gaudinMinus sys p j := by
  rw [conservedQ_def, chiralProjMinus_def, chiralProjPlus_def]

/-- Equivalence between the chiral-projection definition of $Q_j$ (Eq. (6)) and its explicit
expanded form (Eq. (7)) (Section 3, lines 176–181). -/
theorem conservedQ_eq_conservedQExplicit (sys : CentralSpinSystem L A)
    (p : ModelParams L) (j : Fin L) :
    conservedQ sys p j = conservedQExplicit sys p j := by
  rw [conservedQ_eq_chiralProj, gaudinPlus_def, gaudinMinus_def, conservedQExplicit_def]
  have h1 :
      chiralProjMinus sys * (sys.S j .z + gaudinBathCore sys p j) +
          chiralProjPlus sys * (-sys.S j .z + gaudinBathCore sys p j) =
        (chiralProjMinus sys - chiralProjPlus sys) * sys.S j .z +
          (chiralProjMinus sys + chiralProjPlus sys) * gaudinBathCore sys p j := by
    noncomm_ring
  rw [h1, chiralProjMinus_sub_chiralProjPlus, chiralProjMinus_add_chiralProjPlus,
    one_mul, neg_mul, smul_mul_assoc]

private theorem S0_mul_gaudinBathCore (sys : CentralSpinSystem L A)
    (p : ModelParams L) (a : SpinAxis) (j : Fin L) :
    sys.S0 a * gaudinBathCore sys p j = gaudinBathCore sys p j * sys.S0 a := by
  rw [gaudinBathCore_def]
  have hS : ∀ (m : Fin L) (b : SpinAxis), sys.S0 a * sys.S m b = sys.S m b * sys.S0 a :=
    fun m b => S0_mul_S sys a b m
  have hS2 : ∀ (m k : Fin L) (b : SpinAxis),
      sys.S0 a * (sys.S m b * sys.S k b) = (sys.S m b * sys.S k b) * sys.S0 a := fun m k b => by
    rw [← mul_assoc, hS m b, mul_assoc, hS k b, ← mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_sum, sum_mul, mul_one, one_mul, hS, hS2]

private theorem chiralProjMinus_mul_gaudinPlus (sys : CentralSpinSystem L A)
    (p : ModelParams L) (j : Fin L) :
    chiralProjMinus sys * gaudinPlus sys p j = gaudinPlus sys p j * chiralProjMinus sys := by
  rw [chiralProjMinus_def, gaudinPlus_def]
  have h1 := S0_mul_S sys .z .z j
  have h2 := S0_mul_gaudinBathCore sys p .z j
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
    mul_add, add_mul, smul_add, smul_sub, h1, h2]
  abel

private theorem chiralProjPlus_mul_gaudinMinus (sys : CentralSpinSystem L A)
    (p : ModelParams L) (j : Fin L) :
    chiralProjPlus sys * gaudinMinus sys p j = gaudinMinus sys p j * chiralProjPlus sys := by
  rw [chiralProjPlus_def, gaudinMinus_def]
  have h1 := S0_mul_S sys .z .z j
  have h2 := S0_mul_gaudinBathCore sys p .z j
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    mul_neg, neg_mul, smul_add, smul_neg, h1, h2]
  abel

/-- Mutual commutativity of the conserved operators $Q_j$ (Section 3, Eqs. (6)–(7)):
$$[Q_j, Q_k] = 0 \quad \text{for all } j, k \in \{1, \dots, L\}.$$ -/
theorem comm_conservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j k : Fin L) :
    conservedQ sys p j * conservedQ sys p k =
      conservedQ sys p k * conservedQ sys p j := by
  have hdecomp : ∀ i l : Fin L,
      conservedQ sys p i * conservedQ sys p l =
        chiralProjMinus sys * (gaudinPlus sys p i * gaudinPlus sys p l) +
          chiralProjPlus sys * (gaudinMinus sys p i * gaudinMinus sys p l) := fun i l => by
    rw [conservedQ_eq_chiralProj sys p i, conservedQ_eq_chiralProj sys p l]
    calc (chiralProjMinus sys * gaudinPlus sys p i + chiralProjPlus sys * gaudinMinus sys p i) *
          (chiralProjMinus sys * gaudinPlus sys p l + chiralProjPlus sys * gaudinMinus sys p l)
        = chiralProjMinus sys * (gaudinPlus sys p i * chiralProjMinus sys) * gaudinPlus sys p l +
            chiralProjMinus sys * (gaudinPlus sys p i * chiralProjPlus sys) * gaudinMinus sys p l +
            chiralProjPlus sys * (gaudinMinus sys p i * chiralProjMinus sys) * gaudinPlus sys p l +
            chiralProjPlus sys * (gaudinMinus sys p i * chiralProjPlus sys) *
              gaudinMinus sys p l := by noncomm_ring
      _ = (chiralProjMinus sys * chiralProjMinus sys) * (gaudinPlus sys p i * gaudinPlus sys p l) +
            (chiralProjMinus sys * chiralProjPlus sys) *
              (gaudinPlus sys p i * gaudinMinus sys p l) +
            (chiralProjPlus sys * chiralProjMinus sys) *
              (gaudinMinus sys p i * gaudinPlus sys p l) +
            (chiralProjPlus sys * chiralProjPlus sys) *
              (gaudinMinus sys p i * gaudinMinus sys p l) := by
          rw [← chiralProjMinus_mul_gaudinPlus, ← chiralProjPlus_mul_gaudinMinus]
          have hp1 : gaudinPlus sys p i * chiralProjPlus sys =
              chiralProjPlus sys * gaudinPlus sys p i := by
            rw [chiralProjPlus_def, gaudinPlus_def]
            simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
              smul_add, S0_mul_S sys .z .z i, S0_mul_gaudinBathCore sys p .z i]
            abel
          have hm1 : gaudinMinus sys p i * chiralProjMinus sys =
              chiralProjMinus sys * gaudinMinus sys p i := by
            rw [chiralProjMinus_def, gaudinMinus_def]
            simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
              mul_add, add_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
              S0_mul_S sys .z .z i, S0_mul_gaudinBathCore sys p .z i]
            abel
          rw [hp1, hm1]
          noncomm_ring
      _ = chiralProjMinus sys * (gaudinPlus sys p i * gaudinPlus sys p l) +
            chiralProjPlus sys * (gaudinMinus sys p i * gaudinMinus sys p l) := by
          rw [chiralProjMinus_mul_self, chiralProjPlus_mul_self,
            chiralProjMinus_mul_chiralProjPlus, chiralProjPlus_mul_chiralProjMinus,
            zero_mul, zero_mul, add_zero, add_zero]
  rw [hdecomp j k, hdecomp k j, comm_gaudinPlus sys p hp j k, comm_gaudinMinus sys p hp j k]

/-! ## Section 3.4: Weighted Sum $Q = \sum_j f_j^+ f_j^- Q_j$ and $[H^2, Q_j] = 0$ -/

omit [Algebra ℂ A] in
private theorem sum_erase_symm_A (f : Fin L → Fin L → A) :
    ∑ j : Fin L, ∑ k ∈ univ.erase j, f j k =
      ∑ j : Fin L, ∑ k ∈ univ.erase j, f k j := by
  have herase : ∀ (j : Fin L) (g : Fin L → A),
      ∑ k ∈ univ.erase j, g k = ∑ k : Fin L, if k = j then 0 else g k := fun j g => by
    rw [← add_sum_erase univ (fun k => if k = j then 0 else g k) (mem_univ j)]
    simp only [↓reduceIte, zero_add]
    refine sum_congr rfl fun k hk => ?_
    simp [ne_of_mem_erase hk]
  simp_rw [herase]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [hjk, Ne.symm hjk]

private theorem two_smul_sum_erase_eq_sum_add (f : Fin L → Fin L → A) :
    (2 : ℂ) • ∑ j : Fin L, ∑ k ∈ univ.erase j, f j k =
      ∑ j : Fin L, ∑ k ∈ univ.erase j, (f j k + f k j) := by
  have h2 : (2 : ℂ) = 1 + 1 := by norm_num
  rw [h2, add_smul, one_smul]
  nth_rw 2 [sum_erase_symm_A f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => by rw [← sum_add_distrib]

private theorem smul_add7 (c : ℂ) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : A) :
    c • (x₁ + (x₂ + x₃ + x₄ + x₅ + x₆ + x₇)) =
      c • x₁ + (c • x₂ + c • x₃) + (c • x₄ + c • x₅ + c • x₆) + c • x₇ := by
  simp only [smul_add]
  abel

/-- The supersymmetric operator $Q$ decomposes as the weighted sum of the conserved operators
$Q_j$ (Section 3, line 184):
$$Q = \sum_{j=1}^L f_j^+ f_j^- Q_j.$$ -/
theorem operatorQ_eq_sum_conservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) :
    operatorQ sys p =
      ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • conservedQ sys p j := by
  have hexp :
      ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • conservedQ sys p j =
        (∑ j : Fin L,
            ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • (-((2 : ℂ) • (sys.S0 .z * sys.S j .z)))) +
          ((∑ j : Fin L,
              ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • (((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x)) +
            (∑ j : Fin L,
              ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
                (((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y))) +
          ((∑ j : Fin L,
              ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
                (((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x))) +
            (∑ j : Fin L,
              ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
                (((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y))) +
            (∑ j : Fin L,
              ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
                ((2 : ℂ) • ∑ k ∈ univ.erase j,
                  ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
                    (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
                      ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y))))) +
          (∑ j : Fin L,
            ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
              ((2 : ℂ) • ∑ k ∈ univ.erase j,
                ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
                  (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A)))) := by
    simp only [conservedQ_eq_conservedQExplicit, conservedQExplicit_def, gaudinBathCore_def,
      smul_add7, sum_add_distrib]
  have h_S0z :
      ∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • (-((2 : ℂ) • (sys.S0 .z * sys.S j .z))) =
        -((2 : ℂ) •
          (sys.S0 .z * ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • sys.S j .z)) := by
    rw [mul_sum, smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_neg, mul_smul_comm, smul_smul, smul_smul, mul_comm (2 : ℂ)]
  have h_lin :
      (∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
            (((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x)) +
        (∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
            (((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y)) =
        (2 : ℂ) • ∑ j : Fin L,
          (((p.γ * p.fMinus j : ℝ) : ℂ) • sys.S j .x +
            ((p.«λ» * p.fPlus j : ℝ) : ℂ) • sys.S j .y) := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hfp := p.fPlus_ne_zero (hp := hp) j
    have hfm := p.fMinus_ne_zero (hp := hp) j
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      have h : p.fPlus j * p.fMinus j * (2 * p.γ / p.fPlus j) = 2 * (p.γ * p.fMinus j) := by
        field_simp
      exact_mod_cast h
    · congr 1
      have h : p.fPlus j * p.fMinus j * (2 * p.«λ» / p.fMinus j) = 2 * (p.«λ» * p.fPlus j) := by
        field_simp
      exact_mod_cast h
  have h_z_cancel :
      ∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
            ((2 : ℂ) • ∑ k ∈ univ.erase j,
              ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
                (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A))) = 0 := by
    have hpull :
        ∑ j : Fin L,
            ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
              ((2 : ℂ) • ∑ k ∈ univ.erase j,
                ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
                  (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A))) =
          (2 : ℂ) • ∑ j : Fin L, ∑ k ∈ univ.erase j,
            (((p.fPlus j * p.fMinus j * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A))) := by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_comm ((p.fPlus j * p.fMinus j : ℝ) : ℂ) (2 : ℂ), smul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [hpull, two_smul_sum_erase_eq_sum_add]
    refine sum_eq_zero fun j _ => sum_eq_zero fun k hk => ?_
    have hjk : j ≠ k := (ne_of_mem_erase hk).symm
    have hcommz : sys.S k .z * sys.S j .z = sys.S j .z * sys.S k .z :=
      sub_eq_zero.mp (by rw [sys.comm_S k j .z .z]; simp [hjk.symm])
    rw [hcommz, ← add_smul]
    have hcoeff :
        ((p.fPlus j * p.fMinus j * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) +
          ((p.fPlus k * p.fMinus k * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) = 0 := by
      have hsub : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
      rw [hsub, div_neg]
      push_cast
      ring
    rw [hcoeff, zero_smul]
  have h_xy :
      (∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
            (((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x))) +
        (∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
            (((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y))) +
        (∑ j : Fin L,
          ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
            ((2 : ℂ) • ∑ k ∈ univ.erase j,
              ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
                (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
                  ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)))) =
        ∑ j : Fin L, ∑ k : Fin L,
          (((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
            ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) := by
    have hdiag :
        (∑ j : Fin L,
            ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
              (((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x))) +
          (∑ j : Fin L,
            ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
              (((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y))) =
          ∑ j : Fin L,
            (((p.fMinus j * p.fMinus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
              ((p.fPlus j * p.fPlus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hfp := p.fPlus_ne_zero (hp := hp) j
      have hfm := p.fMinus_ne_zero (hp := hp) j
      rw [smul_smul, smul_smul]
      congr 1
      · congr 1
        have h : p.fPlus j * p.fMinus j * (p.fMinus j / p.fPlus j) = p.fMinus j * p.fMinus j := by
          field_simp
        exact_mod_cast h
      · congr 1
        have h : p.fPlus j * p.fMinus j * (p.fPlus j / p.fMinus j) = p.fPlus j * p.fPlus j := by
          field_simp
        exact_mod_cast h
    have hoff :
        ∑ j : Fin L,
            ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
              ((2 : ℂ) • ∑ k ∈ univ.erase j,
                ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
                  (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
                    ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y))) =
          ∑ j : Fin L, ∑ k ∈ univ.erase j,
            (((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
              ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) := by
      have hpull :
          ∑ j : Fin L,
              ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
                ((2 : ℂ) • ∑ k ∈ univ.erase j,
                  ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
                    (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
                      ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y))) =
            (2 : ℂ) • ∑ j : Fin L, ∑ k ∈ univ.erase j,
              (((p.fPlus j * p.fMinus j * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
                  (sys.S j .x * sys.S k .x) +
                ((p.fPlus j * p.fMinus j * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
                  (sys.S j .y * sys.S k .y)) := by
        rw [smul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [smul_comm ((p.fPlus j * p.fMinus j : ℝ) : ℂ) (2 : ℂ), smul_sum]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1 <;> · congr 1; push_cast; ring
      rw [hpull, two_smul_sum_erase_eq_sum_add]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k hk => ?_
      have hjk : j ≠ k := (ne_of_mem_erase hk).symm
      have hε : p.ε j - p.ε k ≠ 0 := sub_ne_zero.mpr (hp.ε_injective.ne hjk)
      have hcommx : sys.S k .x * sys.S j .x = sys.S j .x * sys.S k .x :=
        sub_eq_zero.mp (by rw [sys.comm_S k j .x .x]; simp [hjk.symm])
      have hcommy : sys.S k .y * sys.S j .y = sys.S j .y * sys.S k .y :=
        sub_eq_zero.mp (by rw [sys.comm_S k j .y .y]; simp [hjk.symm])
      rw [hcommx, hcommy]
      have hcombine :
          (((p.fPlus j * p.fMinus j * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (sys.S j .x * sys.S k .x) +
            ((p.fPlus j * p.fMinus j * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (sys.S j .y * sys.S k .y)) +
          (((p.fPlus k * p.fMinus k * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S j .x * sys.S k .x) +
            ((p.fPlus k * p.fMinus k * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S j .y * sys.S k .y)) =
          (((p.fPlus j * p.fMinus j * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) +
              p.fPlus k * p.fMinus k * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S j .x * sys.S k .x)) +
          (((p.fPlus j * p.fMinus j * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) +
              p.fPlus k * p.fMinus k * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S j .y * sys.S k .y)) := by
        push_cast
        simp only [add_smul]
        abel
      rw [hcombine]
      have hfpj_sq := p.fPlus_sq (hp := hp) j
      have hfmj_sq := p.fMinus_sq (hp := hp) j
      have hfpk_sq := p.fPlus_sq (hp := hp) k
      have hfmk_sq := p.fMinus_sq (hp := hp) k
      have hsub : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
      congr 1
      · congr 1; congr 1
        rw [hsub, div_neg]; field_simp; rw [hfpj_sq, hfpk_sq]; ring
      · congr 1; congr 1
        rw [hsub, div_neg]; field_simp; rw [hfmj_sq, hfmk_sq]; ring
    rw [hdiag, hoff, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    exact add_sum_erase univ
      (fun k =>
        ((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
          ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y))
      (mem_univ j)
  rw [hexp, h_S0z, h_lin, h_xy, h_z_cancel, add_zero, operatorQ_def]

/-- Each conserved operator $Q_j$ commutes with the supersymmetric operator $Q$ (Section 3,
lines 184–186):
$$[Q, Q_j] = 0.$$ -/
theorem comm_operatorQ_conservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    operatorQ sys p * conservedQ sys p j =
      conservedQ sys p j * operatorQ sys p := by
  rw [operatorQ_eq_sum_conservedQ sys p hp, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, comm_conservedQ sys p hp k j]

/-- Each conserved operator $Q_j$ commutes with the squared Hamiltonian $H^2$ (Section 3,
line 186):
$$[H^2, Q_j] = 0.$$ -/
theorem comm_hamiltonian_sq_conservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    (hamiltonian sys p.toCouplingParams) ^ 2 * conservedQ sys p j =
      conservedQ sys p j * (hamiltonian sys p.toCouplingParams) ^ 2 := by
  rw [sq, hamiltonian_sq_eq_operatorQ sys p, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    comm_operatorQ_conservedQ sys p hp j]

/-! ## Section 4.1: Modified Conserved Operators $\tilde{Q}_j$ and Spin-$1/2$ Bath Reduction -/

private theorem comm_sub_scalar_one (X Y : A) (c₁ c₂ : ℂ) (hXY : X * Y = Y * X) :
    (X - c₁ • (1 : A)) * (Y - c₂ • (1 : A)) = (Y - c₂ • (1 : A)) * (X - c₁ • (1 : A)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_sub, smul_smul, hXY, mul_comm c₁ c₂]
  abel

/-- Mutual commutativity of the modified conserved operators $\tilde{Q}_j$ (Section 4, Eq. (8)):
$$[\tilde{Q}_j, \tilde{Q}_k] = 0 \quad \text{for all } j, k \in \{1, \dots, L\}.$$ -/
theorem comm_modifiedConservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j k : Fin L) :
    modifiedConservedQ sys p j * modifiedConservedQ sys p k =
      modifiedConservedQ sys p k * modifiedConservedQ sys p j := by
  rw [modifiedConservedQ_def, modifiedConservedQ_def]
  exact comm_sub_scalar_one _ _ _ _ (comm_conservedQ sys p hp j k)

/-- Each modified conserved operator $\tilde{Q}_j$ commutes with $Q$ (Section 4, Eq. (8)):
$$[Q, \tilde{Q}_j] = 0.$$ -/
theorem comm_operatorQ_modifiedConservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    operatorQ sys p * modifiedConservedQ sys p j =
      modifiedConservedQ sys p j * operatorQ sys p := by
  rw [modifiedConservedQ_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, comm_operatorQ_conservedQ sys p hp j]

/-- Each modified conserved operator $\tilde{Q}_j$ commutes with $H^2$ (Section 4, Eq. (8)):
$$[H^2, \tilde{Q}_j] = 0.$$ -/
theorem comm_hamiltonian_sq_modifiedConservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    (hamiltonian sys p.toCouplingParams) ^ 2 * modifiedConservedQ sys p j =
      modifiedConservedQ sys p j * (hamiltonian sys p.toCouplingParams) ^ 2 := by
  rw [modifiedConservedQ_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, comm_hamiltonian_sq_conservedQ sys p hp j]

/-- When all bath particles have spin $1/2$ (`sys.IsSpinHalfBath`, so $(S_j^x)^2 = (S_j^y)^2 =
\frac{1}{4} I$), the quadratic single-site terms $\frac{f_j^-}{f_j^+}(S_j^x)^2 +
\frac{f_j^+}{f_j^-}(S_j^y)^2$ in $Q_j$ cancel the scalar shift in $\tilde{Q}_j$ (Section 4,
lines 190–196). -/
theorem modifiedConservedQ_eq_of_isSpinHalfBath (sys : CentralSpinSystem L A)
    (hBath : sys.IsSpinHalfBath) (p : ModelParams L) (j : Fin L) :
    modifiedConservedQ sys p j =
      -((2 : ℂ) • (sys.S0 .z * sys.S j .z)) +
        ((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
        ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y +
        (2 : ℂ) • ∑ k ∈ univ.erase j,
          ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
              ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) +
        (2 : ℂ) • ∑ k ∈ univ.erase j,
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A)) := by
  rw [modifiedConservedQ_def, conservedQ_eq_conservedQExplicit, conservedQExplicit_def,
    gaudinBathCore_def, hBath.S_sq j .x, hBath.S_sq j .y]
  have hshift :
      ((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (((1 / 4 : ℝ) : ℂ) • (1 : A)) +
        ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (((1 / 4 : ℝ) : ℂ) • (1 : A)) =
        (((1 / 4 : ℝ) * (p.fMinus j / p.fPlus j + p.fPlus j / p.fMinus j) : ℝ) : ℂ) • (1 : A) := by
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  rw [← hshift]
  abel

/-- Expression of the supersymmetric operator $Q$ in terms of the modified conserved operators
$\tilde{Q}_j$ (Section 4, lines 293–295):
$$Q = \sum_{j=1}^L f_j^+ f_j^-\left(\tilde{Q}_j + \frac{f_j^-}{4 f_j^+} I +
\frac{f_j^+}{4 f_j^-} I\right).$$ -/
theorem operatorQ_eq_sum_modifiedConservedQ (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) :
    operatorQ sys p =
      ∑ j : Fin L,
        ((p.fPlus j * p.fMinus j : ℝ) : ℂ) •
          (modifiedConservedQ sys p j +
            ((p.fMinus j / (4 * p.fPlus j) + p.fPlus j / (4 * p.fMinus j) : ℝ) : ℂ) • (1 : A)) := by
  rw [operatorQ_eq_sum_conservedQ sys p hp]
  refine sum_congr rfl fun j _ => ?_
  rw [modifiedConservedQ_def]
  congr 1
  have hscalar :
      (((1 / 4 : ℝ) * (p.fMinus j / p.fPlus j + p.fPlus j / p.fMinus j) : ℝ) : ℂ) =
        ((p.fMinus j / (4 * p.fPlus j) + p.fPlus j / (4 * p.fMinus j) : ℝ) : ℂ) := by
    congr 1; ring
  rw [hscalar, sub_add_cancel]

/-- For any simultaneous eigenstate $\psi \in V$ of the modified conserved operators $\tilde{Q}_j$
with eigenvalues $\tilde{q}_j \in \mathbb{C}$ in an $A$-module $V$, the operator $Q$ acts on $\psi$
with the scalar eigenvalue $\mathcal{Q} = \mathrm{eigenvalueQ}\ p\ \tilde{q}$ (Section 4,
lines 293–295). -/
theorem operatorQ_mul_of_modifiedConservedQ_eigenstate {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (hp : p.WellFormed)
    (q : Fin L → ℂ) (ψ : V)
    (hψ : ∀ j : Fin L, modifiedConservedQ sys p j • ψ = q j • ψ) :
    operatorQ sys p • ψ = eigenvalueQ p q • ψ := by
  rw [operatorQ_eq_sum_modifiedConservedQ sys p hp, sum_smul, eigenvalueQ_def, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_assoc, add_smul, hψ j, smul_assoc, one_smul, ← add_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- For any simultaneous eigenstate $\psi \in V$ of the modified conserved operators $\tilde{Q}_j$
with eigenvalues $\tilde{q}_j \in \mathbb{C}$ in an $A$-module $V$, the squared Hamiltonian $H^2$
acts on $\psi$ with the eigenvalue $E^2 = \gamma^2 + \lambda^2 + \mu^2 + \mathcal{Q}$ (Section 4,
Eq. (13)). -/
theorem hamiltonian_sq_mul_of_modifiedConservedQ_eigenstate {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (hp : p.WellFormed)
    (q : Fin L → ℂ) (ψ : V)
    (hψ : ∀ j : Fin L, modifiedConservedQ sys p j • ψ = q j • ψ) :
    (hamiltonian sys p.toCouplingParams) ^ 2 • ψ =
      ((p.γ : ℂ) ^ 2 + (p.«λ» : ℂ) ^ 2 + (p.μ : ℂ) ^ 2 + eigenvalueQ p q) • ψ := by
  rw [sq, hamiltonian_sq_eq_operatorQ sys p, add_smul, smul_assoc, one_smul,
    operatorQ_mul_of_modifiedConservedQ_eigenstate sys p hp q ψ hψ, ← add_smul]
  push_cast
  rfl

end Papers.arxiv_2303_17837
