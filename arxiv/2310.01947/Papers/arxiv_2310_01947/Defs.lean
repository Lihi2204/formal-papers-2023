module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Hausdorff

/-!
# Core Definitions for $\psi$-Well, $\psi$-Badly, and Exact Approximable Sets

This module defines the fundamental Diophantine approximation sets on the unit cube
$[0, 1]^d \subseteq \mathbb{R}^d$ (equipped with the supremum norm on `Fin d → ℝ`) used in the
study of $\psi$-badly approximable points in arbitrary ambient dimension $d$, together with their
unfolding APIs, monotonicity properties, Jarník–Besicovitch Hausdorff dimension upper bounds,
Dirichlet-threshold collapse (Remark 2), and concrete benchmark witnesses on
$\mathrm{Fin}\,2 \to \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2310.01947».psiPower`: power-law approximation function $\psi_\tau(q) = q^{-\tau}$.
- `Papers.«arxiv-2310.01947».ratPoint`: rational point $p / q \in \mathbb{R}^d$ for
  $(p, q) \in \mathbb{Z}^d \times \mathbb{N}$.
- `Papers.«arxiv-2310.01947».wellApproxCube`: $\psi$-well approximable set
  $\mathcal{W}_d(\psi) \subseteq [0, 1]^d$.
- `Papers.«arxiv-2310.01947».wellApproxCubeOf`: restricted $\psi$-well approximable set
  $\mathcal{W}_d(Q, \psi) \subseteq [0, 1]^d$ for a subset
  $Q \subseteq \mathbb{Z}^d \times \mathbb{N}$.
- `Papers.«arxiv-2310.01947».diffApproxCube`: difference set
  $D_d(\psi, \phi) = \mathcal{W}_d(\psi) \setminus \mathcal{W}_d(\phi)$.
- `Papers.«arxiv-2310.01947».psiBadlyApproxCube`: $\psi$-badly approximable set
  $\mathrm{Bad}_d(\psi) = \mathcal{W}_d(\psi) \setminus
  \bigcap_{k \ge 1} \mathcal{W}_d(k^{-1}\psi)$.
- `Papers.«arxiv-2310.01947».exactApproxCube`: exact approximation order set
  $\mathrm{Exact}_d(\psi) = \mathcal{W}_d(\psi) \setminus
  \bigcup_{k \ge 1} \mathcal{W}_d((1 - k^{-1})\psi)$.
- `Papers.«arxiv-2310.01947».dimH_wellApproxCube_psiPower_le`,
  `Papers.«arxiv-2310.01947».dimH_psiBadlyApproxCube_inter_le`,
  `Papers.«arxiv-2310.01947».dimH_diffApproxCube_inter_le`: Jarník–Besicovitch Hausdorff
  dimension upper bounds.
- `Papers.«arxiv-2310.01947».wellApproxCube_mul_psiPower_eq_unitCube_of_lt_inv`,
  `Papers.«arxiv-2310.01947».psiBadlyApproxCube_psiPower_eq_empty_of_lt_inv`: Dirichlet-threshold
  collapse for $\tau < 1/d$.
- `Papers.«arxiv-2310.01947».zero_mem_wellApproxCube_fin_two`,
  `Papers.«arxiv-2310.01947».zero_notMem_psiBadlyApproxCube_fin_two`,
  `Papers.«arxiv-2310.01947».sqrt_two_sub_one_zero_notMem_wellApproxCube_fin_two`: positive and
  negative planar benchmark witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$.

## Source correspondence

Corresponds to Section `\label{intro}` (Introduction, definitions and Remark 2) and the definition
of $\mathcal{W}_d(Q(N, \tau), \psi)$ in Section `\label{subset_W(psi)}` of `arXiv:2310.01947v1`:
- `Papers.«arxiv-2310.01947».psiPower`: $\psi_\tau(q) = q^{-\tau}$.
- `Papers.«arxiv-2310.01947».ratPoint`: rational centre $p / q \in \mathbb{R}^d$.
- `Papers.«arxiv-2310.01947».wellApproxCube`: $\mathcal{W}_d(\psi)$.
- `Papers.«arxiv-2310.01947».wellApproxCubeOf`: $\mathcal{W}_d(Q, \psi)$.
- `Papers.«arxiv-2310.01947».diffApproxCube`,
  `Papers.«arxiv-2310.01947».mem_diffApproxCube_iff_eventually`: $D_d(\psi, \phi)$.
- `Papers.«arxiv-2310.01947».psiBadlyApproxCube`,
  `Papers.«arxiv-2310.01947».psiBadlyApproxCube_eq_iUnion_diffApproxCube`: $\mathrm{Bad}_d(\psi)$.
- `Papers.«arxiv-2310.01947».exactApproxCube`,
  `Papers.«arxiv-2310.01947».exactApproxCube_eq_iInter_diffApproxCube`,
  `Papers.«arxiv-2310.01947».exactApproxCube_subset_psiBadlyApproxCube`: $\mathrm{Exact}_d(\psi)$.
- `Papers.«arxiv-2310.01947».dimH_wellApproxCube_psiPower_le`,
  `Papers.«arxiv-2310.01947».dimH_psiBadlyApproxCube_inter_le`,
  `Papers.«arxiv-2310.01947».dimH_diffApproxCube_inter_le`: upper bound via Jarník–Besicovitch.
- `Papers.«arxiv-2310.01947».wellApproxCube_mul_psiPower_eq_unitCube_of_lt_inv`,
  `Papers.«arxiv-2310.01947».psiBadlyApproxCube_psiPower_eq_empty_of_lt_inv`:
  Remark 2 ($\tau < 1/d$).

-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

/-! ### Power-Law Approximation Function and Rational Points -/

section PsiPowerAndRatPoint

/-- The power-law approximation function $\psi_\tau(q) = q^{-\tau}$ for $\tau \in \mathbb{R}$ and
$q \in \mathbb{N}$. -/
noncomputable def psiPower (τ : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) ^ (-τ)

/-- Explicit unfolding formula for `psiPower`. -/
theorem psiPower_def (τ : ℝ) (q : ℕ) : psiPower τ q = (q : ℝ) ^ (-τ) :=
  rfl

/-- For every positive denominator $q > 0$, $\psi_\tau(q) > 0$. -/
theorem psiPower_pos (τ : ℝ) {q : ℕ} (hq : 0 < q) : 0 < psiPower τ q :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 hq) (-τ)

/-- For every $\tau \in \mathbb{R}$ and $q \in \mathbb{N}$, $\psi_\tau(q) \ge 0$. -/
theorem psiPower_nonneg (τ : ℝ) (q : ℕ) : 0 ≤ psiPower τ q :=
  Real.rpow_nonneg (Nat.cast_nonneg q) (-τ)

/-- For $\tau \ge 0$, the power-law function $q \mapsto \psi_\tau(q)$ is antitone on the positive
integers $\{q \in \mathbb{N} : 1 \le q\}$. -/
theorem psiPower_antitoneOn {τ : ℝ} (hτ : 0 ≤ τ) : AntitoneOn (psiPower τ) (Ici 1) := by
  intro a ha b hb hab
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  exact Real.rpow_le_rpow_of_nonpos ha_pos (Nat.cast_le.2 hab) (neg_nonpos.2 hτ)

/-- For every positive denominator $q > 0$, $\psi_\tau(q) / q = q^{-(1 + \tau)}$. -/
theorem psiPower_div_eq (τ : ℝ) {q : ℕ} (hq : 0 < q) :
    psiPower τ q / (q : ℝ) = (q : ℝ) ^ (-(1 + τ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [psiPower_def, div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqR]
  congr 1
  ring

/-- The rational point $p / q \in \mathbb{R}^d$ associated with
$(p, q) \in \mathbb{Z}^d \times \mathbb{N}$. -/
noncomputable def ratPoint {d : ℕ} (p : Fin d → ℤ) (q : ℕ) : Fin d → ℝ :=
  fun i ↦ (p i : ℝ) / (q : ℝ)

/-- Explicit formula for `ratPoint`. -/
theorem ratPoint_def {d : ℕ} (p : Fin d → ℤ) (q : ℕ) :
    ratPoint p q = fun i ↦ (p i : ℝ) / (q : ℝ) :=
  rfl

@[simp, grind =]
theorem ratPoint_apply {d : ℕ} (p : Fin d → ℤ) (q : ℕ) (i : Fin d) :
    ratPoint p q i = (p i : ℝ) / (q : ℝ) :=
  rfl

/-- Membership in the open sup-norm ball $B(p/q, r)$ around a rational point for positive radius
$r > 0$. -/
theorem dist_ratPoint_lt_iff {d : ℕ} {p : Fin d → ℤ} {q : ℕ} {x : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) :
    x ∈ ball (ratPoint p q) r ↔ ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < r := by
  rw [mem_ball, dist_pi_lt_iff hr]
  simp only [Real.dist_eq, ratPoint_apply]

end PsiPowerAndRatPoint

/-! ### $\psi$-Well Approximable Sets on the Unit Cube -/

section WellApproxCube

/-- The set $\mathcal{W}_d(\psi) \subseteq [0, 1]^d$ of $\psi$-well approximable points in the unit
cube, defined by strict simultaneous rational approximation $|x_i - p_i / q| < \psi(q) / q$ for
infinitely many pairs $(p, q) \in \mathbb{Z}^d \times \mathbb{N}_{> 0}$. -/
def wellApproxCube (d : ℕ) (ψ : ℕ → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ Icc (0 : Fin d → ℝ) 1 |
    {pq : (Fin d → ℤ) × ℕ |
      0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite}

/-- Explicit set-builder formula for `wellApproxCube`. -/
theorem wellApproxCube_def (d : ℕ) (ψ : ℕ → ℝ) :
    wellApproxCube d ψ =
      {x ∈ Icc (0 : Fin d → ℝ) 1 |
        {pq : (Fin d → ℤ) × ℕ |
          0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite} :=
  rfl

@[simp, grind =]
theorem mem_wellApproxCube_iff {d : ℕ} {ψ : ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ wellApproxCube d ψ ↔
      x ∈ Icc (0 : Fin d → ℝ) 1 ∧
        {pq : (Fin d → ℤ) × ℕ |
          0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite :=
  Iff.rfl

/-- Every $\psi$-well approximable point in $\mathcal{W}_d(\psi)$ lies in $[0, 1]^d$. -/
theorem wellApproxCube_subset_unitCube (d : ℕ) (ψ : ℕ → ℝ) :
    wellApproxCube d ψ ⊆ Icc (0 : Fin d → ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Monotonicity of $\mathcal{W}_d(\psi)$ in $\psi$ on positive denominators. -/
theorem wellApproxCube_mono {d : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ q, 0 < q → ψ₁ q ≤ ψ₂ q) :
    wellApproxCube d ψ₁ ⊆ wellApproxCube d ψ₂ := by
  rintro x ⟨hx_cube, hx_inf⟩
  refine ⟨hx_cube, hx_inf.mono ?_⟩
  rintro ⟨p, q⟩ ⟨hq, hp⟩
  refine ⟨hq, fun i ↦ (hp i).trans_le ?_⟩
  exact div_le_div_of_nonneg_right (hψ q hq) (Nat.cast_nonneg q)

private lemma finite_numerators_of_approx {d : ℕ} (x : Fin d → ℝ) (ψ : ℕ → ℝ) {q : ℕ}
    (hq : 0 < q) :
    {p : Fin d → ℤ | ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < ψ q / (q : ℝ)}.Finite := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hsub : {p : Fin d → ℤ | ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < ψ q / (q : ℝ)} ⊆
      Set.pi univ (fun i ↦ Icc (⌊(q : ℝ) * x i - ψ q⌋ : ℤ) (⌈(q : ℝ) * x i + ψ q⌉ : ℤ)) := by
    intro p hp i _
    have hi := hp i
    have hmul : |(q : ℝ) * x i - (p i : ℝ)| < ψ q := by
      have heq : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
        field_simp [hqR.ne']
      rw [heq, abs_div, abs_of_pos hqR, div_lt_div_iff_of_pos_right hqR] at hi
      exact hi
    have habs := abs_lt.1 hmul
    constructor
    · exact Int.floor_le_iff.2 (by linarith)
    · exact Int.le_ceil_iff.2 (by linarith)
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset hsub

/-- Infinitely many approximating pairs $(p, q) \in \mathbb{Z}^d \times \mathbb{N}_{>0}$ occur if
and only if infinitely many positive denominators $q$ admit an approximating numerator
$p \in \mathbb{Z}^d$. -/
theorem mem_wellApproxCube_iff_infinite_den {d : ℕ} {ψ : ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ wellApproxCube d ψ ↔
      x ∈ Icc (0 : Fin d → ℝ) 1 ∧
        {q : ℕ | 0 < q ∧
          ∃ p : Fin d → ℤ, ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < ψ q / (q : ℝ)}.Infinite := by
  rw [mem_wellApproxCube_iff]
  refine and_congr_right fun _ ↦ ?_
  set S : Set ((Fin d → ℤ) × ℕ) :=
    {pq | 0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}
  set D : Set ℕ :=
    {q | 0 < q ∧ ∃ p : Fin d → ℤ, ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < ψ q / (q : ℝ)}
  have himg : Prod.snd '' S = D := by
    ext q
    simp only [mem_image, mem_ofPred_eq, Prod.exists, S, D]
    constructor
    · rintro ⟨p, q', ⟨hq', hp'⟩, rfl⟩
      exact ⟨hq', p, hp'⟩
    · rintro ⟨hq, p, hp⟩
      exact ⟨p, q, ⟨hq, hp⟩, rfl⟩
  constructor
  · intro hS_inf
    by_contra hD_fin
    rw [Set.not_infinite] at hD_fin
    have hS_sub : S ⊆ ⋃ q ∈ D,
        (fun p : Fin d → ℤ ↦ (p, q)) ''
          {p : Fin d → ℤ | ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < ψ q / (q : ℝ)} := by
      rintro ⟨p, q⟩ ⟨hq, hp⟩
      exact mem_biUnion ⟨hq, p, hp⟩ ⟨p, hp, rfl⟩
    have hS_fin : S.Finite := by
      refine (hD_fin.biUnion fun q hq ↦ ?_).subset hS_sub
      exact (finite_numerators_of_approx x ψ hq.1).image _
    exact hS_inf hS_fin
  · intro hD_inf
    rw [← himg] at hD_inf
    exact hD_inf.of_image Prod.snd

/-- Every point of $\mathcal{W}_d(\psi)$ belongs to
`TauCeti.psiApproximableSet (Fin d) ψ ∩ [0, 1]^d`. -/
theorem wellApproxCube_subset_psiApproximableSet (d : ℕ) (ψ : ℕ → ℝ) :
    wellApproxCube d ψ ⊆ psiApproximableSet (Fin d) ψ ∩ Icc 0 1 := by
  intro x hx
  rw [mem_wellApproxCube_iff_infinite_den] at hx
  refine ⟨mem_psiApproximableSet_iff_infinite.2 ?_, hx.1⟩
  refine hx.2.mono ?_
  rintro q ⟨hq, p, hp⟩
  refine ⟨hq, p, fun i ↦ ?_⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hi := hp i
  have heq : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
    field_simp [hqR.ne']
  rw [heq, abs_div, abs_of_pos hqR, div_lt_div_iff_of_pos_right hqR] at hi
  exact hi.le

/-- **Jarník–Besicovitch Hausdorff dimension upper bound** for $\mathcal{W}_d(\psi_\tau)$:
for $d \ge 1$ and $\tau > 1/d$,
$\dim_{\mathrm{H}}(\mathcal{W}_d(\psi_\tau)) \le \frac{d + 1}{1 + \tau}$. -/
theorem dimH_wellApproxCube_psiPower_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : (d : ℝ)⁻¹ < τ) :
    dimH (wellApproxCube d (psiPower τ)) ≤ ENNReal.ofReal ((d + 1 : ℝ) / (1 + τ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hτ' : (Fintype.card (Fin d) : ℝ)⁻¹ < τ := by simpa using hτ
  have hsub : wellApproxCube d (psiPower τ) ⊆
      psiApproximableSet (Fin d) (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) :=
    (wellApproxCube_subset_psiApproximableSet d (psiPower τ)).trans inter_subset_left
  calc dimH (wellApproxCube d (psiPower τ))
      ≤ dimH (psiApproximableSet (Fin d) (fun q : ℕ ↦ (q : ℝ) ^ (-τ))) := dimH_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card (Fin d) + 1 : ℝ) / (τ + 1)) :=
        dimH_psiApproximableSet_rpow_neg_le hτ'
    _ = ENNReal.ofReal ((d + 1 : ℝ) / (1 + τ)) := by
        simp only [Fintype.card_fin, add_comm τ 1]

end WellApproxCube

/-! ### Restricted $\psi$-Well Approximable Sets $\mathcal{W}_d(Q, \psi)$ -/

section WellApproxCubeOf

/-- The restricted $\psi$-well approximable set $\mathcal{W}_d(Q, \psi) \subseteq [0, 1]^d$
formed using only rational approximations
$(p, q) \in Q \subseteq \mathbb{Z}^d \times \mathbb{N}$. -/
def wellApproxCubeOf (d : ℕ) (Q : Set ((Fin d → ℤ) × ℕ)) (ψ : ℕ → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ Icc (0 : Fin d → ℝ) 1 |
    {pq ∈ Q |
      0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite}

/-- Explicit set-builder formula for `wellApproxCubeOf`. -/
theorem wellApproxCubeOf_def (d : ℕ) (Q : Set ((Fin d → ℤ) × ℕ)) (ψ : ℕ → ℝ) :
    wellApproxCubeOf d Q ψ =
      {x ∈ Icc (0 : Fin d → ℝ) 1 |
        {pq ∈ Q |
          0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite} :=
  rfl

@[simp, grind =]
theorem mem_wellApproxCubeOf_iff {d : ℕ} {Q : Set ((Fin d → ℤ) × ℕ)} {ψ : ℕ → ℝ}
    {x : Fin d → ℝ} :
    x ∈ wellApproxCubeOf d Q ψ ↔
      x ∈ Icc (0 : Fin d → ℝ) 1 ∧
        {pq ∈ Q |
          0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite :=
  Iff.rfl

@[simp, grind =]
theorem wellApproxCubeOf_univ (d : ℕ) (ψ : ℕ → ℝ) :
    wellApproxCubeOf d univ ψ = wellApproxCube d ψ := by
  ext x
  simp only [mem_wellApproxCubeOf_iff, mem_wellApproxCube_iff, mem_univ, true_and]

/-- Restricting the rational index set $Q$ produces a subset of $\mathcal{W}_d(\psi)$. -/
theorem wellApproxCubeOf_subset_wellApproxCube (d : ℕ) (Q : Set ((Fin d → ℤ) × ℕ)) (ψ : ℕ → ℝ) :
    wellApproxCubeOf d Q ψ ⊆ wellApproxCube d ψ := by
  rintro x ⟨hx_cube, hx_inf⟩
  refine ⟨hx_cube, hx_inf.mono ?_⟩
  rintro pq ⟨_, h2⟩
  exact h2

/-- Monotonicity of $\mathcal{W}_d(Q, \psi)$ in $\psi$ on positive denominators. -/
theorem wellApproxCubeOf_mono {d : ℕ} {Q : Set ((Fin d → ℤ) × ℕ)} {ψ₁ ψ₂ : ℕ → ℝ}
    (hψ : ∀ q, 0 < q → ψ₁ q ≤ ψ₂ q) :
    wellApproxCubeOf d Q ψ₁ ⊆ wellApproxCubeOf d Q ψ₂ := by
  rintro x ⟨hx_cube, hx_inf⟩
  refine ⟨hx_cube, hx_inf.mono ?_⟩
  rintro ⟨p, q⟩ ⟨hQ, hq, hp⟩
  refine ⟨hQ, hq, fun i ↦ (hp i).trans_le ?_⟩
  exact div_le_div_of_nonneg_right (hψ q hq) (Nat.cast_nonneg q)

/-- Monotonicity of $\mathcal{W}_d(Q, \psi)$ in the rational index set $Q$. -/
theorem wellApproxCubeOf_subset_of_subset {d : ℕ} {Q₁ Q₂ : Set ((Fin d → ℤ) × ℕ)}
    (hQ : Q₁ ⊆ Q₂) (ψ : ℕ → ℝ) :
    wellApproxCubeOf d Q₁ ψ ⊆ wellApproxCubeOf d Q₂ ψ := by
  rintro x ⟨hx_cube, hx_inf⟩
  refine ⟨hx_cube, hx_inf.mono ?_⟩
  rintro pq ⟨h1, h2⟩
  exact ⟨hQ h1, h2⟩

/-- Ball characterization of $\mathcal{W}_d(Q, \psi)$ when $\psi(q) > 0$ for all $q > 0$. -/
theorem mem_wellApproxCubeOf_iff_ball {d : ℕ} {Q : Set ((Fin d → ℤ) × ℕ)} {ψ : ℕ → ℝ}
    (hψ : ∀ q, 0 < q → 0 < ψ q) {x : Fin d → ℝ} :
    x ∈ wellApproxCubeOf d Q ψ ↔
      x ∈ Icc (0 : Fin d → ℝ) 1 ∧
        {pq ∈ Q | 0 < pq.2 ∧ x ∈ ball (ratPoint pq.1 pq.2) (ψ pq.2 / (pq.2 : ℝ))}.Infinite := by
  rw [mem_wellApproxCubeOf_iff]
  refine and_congr_right fun _ ↦ ?_
  have heq :
      {pq ∈ Q | 0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)} =
      {pq ∈ Q | 0 < pq.2 ∧ x ∈ ball (ratPoint pq.1 pq.2) (ψ pq.2 / (pq.2 : ℝ))} := by
    ext ⟨p, q⟩
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun hq ↦ ?_
    exact (dist_ratPoint_lt_iff (div_pos (hψ q hq) (Nat.cast_pos.2 hq))).symm
  rw [heq]

end WellApproxCubeOf

/-! ### Difference Sets $D_d(\psi, \phi)$, $\psi$-Badly Approximable, and Exact Sets -/

section DiffBadExact

/-- The difference approximation set
$D_d(\psi, \phi) = \mathcal{W}_d(\psi) \setminus \mathcal{W}_d(\phi)$. -/
def diffApproxCube (d : ℕ) (ψ φ : ℕ → ℝ) : Set (Fin d → ℝ) :=
  wellApproxCube d ψ \ wellApproxCube d φ

/-- Explicit set-difference formula for `diffApproxCube`. -/
theorem diffApproxCube_def (d : ℕ) (ψ φ : ℕ → ℝ) :
    diffApproxCube d ψ φ = wellApproxCube d ψ \ wellApproxCube d φ :=
  rfl

@[simp, grind =]
theorem mem_diffApproxCube_iff {d : ℕ} {ψ φ : ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ diffApproxCube d ψ φ ↔ x ∈ wellApproxCube d ψ ∧ x ∉ wellApproxCube d φ :=
  Iff.rfl

/-- Inclusion $D_d(\psi, \phi) \subseteq \mathcal{W}_d(\psi)$. -/
theorem diffApproxCube_subset_wellApproxCube (d : ℕ) (ψ φ : ℕ → ℝ) :
    diffApproxCube d ψ φ ⊆ wellApproxCube d ψ :=
  sdiff_subset

/-- Antitonicity of $D_d(\psi, \phi)$ in the second approximation function $\phi$ on positive
denominators. -/
theorem diffApproxCube_anti_right {d : ℕ} {ψ φ₁ φ₂ : ℕ → ℝ} (hφ : ∀ q, 0 < q → φ₁ q ≤ φ₂ q) :
    diffApproxCube d ψ φ₂ ⊆ diffApproxCube d ψ φ₁ :=
  sdiff_subset_sdiff_right (wellApproxCube_mono hφ)

/-- Explicit eventual-lower-bound characterization of $D_d(\psi, \phi)$:
$x \in D_d(\psi, \phi)$ if and only if $x \in [0, 1]^d$, infinitely many pairs
$(p, q) \in \mathbb{Z}^d \times \mathbb{N}_{> 0}$ satisfy $|x_i - p_i / q| < \psi(q) / q$ for all
$i$, and for all sufficiently large denominators $q$ every $p \in \mathbb{Z}^d$ has some coordinate
with $\phi(q) / q \le |x_i - p_i / q|$. -/
theorem mem_diffApproxCube_iff_eventually {d : ℕ} {ψ φ : ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ diffApproxCube d ψ φ ↔
      x ∈ Icc (0 : Fin d → ℝ) 1 ∧
        {pq : (Fin d → ℤ) × ℕ |
          0 < pq.2 ∧ ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < ψ pq.2 / (pq.2 : ℝ)}.Infinite ∧
        ∃ Q₀ : ℕ, ∀ q ≥ Q₀, 0 < q → ∀ p : Fin d → ℤ,
          ∃ i : Fin d, φ q / (q : ℝ) ≤ |x i - (p i : ℝ) / (q : ℝ)| := by
  rw [mem_diffApproxCube_iff, mem_wellApproxCube_iff, mem_wellApproxCube_iff_infinite_den]
  constructor
  · rintro ⟨⟨hx_cube, hx_inf⟩, hx_not⟩
    refine ⟨hx_cube, hx_inf, ?_⟩
    have hfin : {q : ℕ | 0 < q ∧
        ∃ p : Fin d → ℤ, ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < φ q / (q : ℝ)}.Finite := by
      by_contra hinf
      exact hx_not ⟨hx_cube, hinf⟩
    obtain ⟨B, hB⟩ := hfin.bddAbove
    refine ⟨B + 1, fun q hqB hq_pos p ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : q ∈ {q : ℕ | 0 < q ∧
        ∃ p : Fin d → ℤ, ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < φ q / (q : ℝ)} :=
      ⟨hq_pos, p, hlt⟩
    have hle : q ≤ B := hB hmem
    omega
  · rintro ⟨hx_cube, hx_inf, ⟨Q₀, hQ₀⟩⟩
    refine ⟨⟨hx_cube, hx_inf⟩, ?_⟩
    rintro ⟨_, hinf⟩
    have hsub : {q : ℕ | 0 < q ∧
        ∃ p : Fin d → ℤ, ∀ i, |x i - (p i : ℝ) / (q : ℝ)| < φ q / (q : ℝ)} ⊆ Iio Q₀ := by
      rintro q ⟨hq_pos, p, hp⟩
      by_contra hge
      rw [mem_Iio, not_lt] at hge
      obtain ⟨i, hi⟩ := hQ₀ q hge hq_pos p
      exact hi.not_gt (hp i)
    exact hinf ((finite_lt_nat Q₀).subset hsub)

/-- The set $\mathrm{Bad}_d(\psi) = \mathcal{W}_d(\psi) \setminus \bigcap_{k \ge 1}
\mathcal{W}_d(k^{-1} \psi)$ of $\psi$-badly approximable points in $[0, 1]^d$. -/
noncomputable def psiBadlyApproxCube (d : ℕ) (ψ : ℕ → ℝ) : Set (Fin d → ℝ) :=
  wellApproxCube d ψ \ ⋂ k : ℕ, wellApproxCube d (fun q ↦ (1 / ((k : ℝ) + 1)) * ψ q)

/-- Explicit formula for `psiBadlyApproxCube`. -/
theorem psiBadlyApproxCube_def (d : ℕ) (ψ : ℕ → ℝ) :
    psiBadlyApproxCube d ψ =
      wellApproxCube d ψ \ ⋂ k : ℕ, wellApproxCube d (fun q ↦ (1 / ((k : ℝ) + 1)) * ψ q) :=
  rfl

@[simp, grind =]
theorem mem_psiBadlyApproxCube_iff {d : ℕ} {ψ : ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ psiBadlyApproxCube d ψ ↔
      x ∈ wellApproxCube d ψ ∧
        ∃ k : ℕ, x ∉ wellApproxCube d (fun q ↦ (1 / ((k : ℝ) + 1)) * ψ q) := by
  simp only [psiBadlyApproxCube_def, Set.mem_sdiff, mem_iInter, not_forall]

/-- Equivalent representation $\mathrm{Bad}_d(\psi) = \bigcup_{k \ge 1} D_d(\psi, k^{-1}\psi)$. -/
theorem psiBadlyApproxCube_eq_iUnion_diffApproxCube (d : ℕ) (ψ : ℕ → ℝ) :
    psiBadlyApproxCube d ψ =
      ⋃ k : ℕ, diffApproxCube d ψ (fun q ↦ (1 / ((k : ℝ) + 1)) * ψ q) := by
  ext x
  simp only [mem_psiBadlyApproxCube_iff, mem_iUnion, mem_diffApproxCube_iff, exists_and_left]

/-- For every $C > 0$ and nonnegative $\psi$ on positive denominators,
$D_d(\psi, C \psi) \subseteq \mathrm{Bad}_d(\psi)$. -/
theorem diffApproxCube_mul_subset_psiBadlyApproxCube {d : ℕ} {ψ : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hψ : ∀ q, 0 < q → 0 ≤ ψ q) :
    diffApproxCube d ψ (fun q ↦ C * ψ q) ⊆ psiBadlyApproxCube d ψ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hC
  rw [psiBadlyApproxCube_eq_iUnion_diffApproxCube]
  refine subset_trans ?_ (subset_iUnion _ k)
  refine diffApproxCube_anti_right fun q hq ↦ ?_
  exact mul_le_mul_of_nonneg_right hk.le (hψ q hq)

/-- Inclusion $\mathrm{Bad}_d(\psi) \subseteq \mathcal{W}_d(\psi)$. -/
theorem psiBadlyApproxCube_subset_wellApproxCube (d : ℕ) (ψ : ℕ → ℝ) :
    psiBadlyApproxCube d ψ ⊆ wellApproxCube d ψ :=
  sdiff_subset

/-- Jarník–Besicovitch Hausdorff dimension upper bound for $\mathrm{Bad}_d(\psi_\tau) \cap S$:
for $d \ge 1$ and $\tau > 1/d$,
$\dim_{\mathrm{H}}(\mathrm{Bad}_d(\psi_\tau) \cap S) \le \frac{d + 1}{1 + \tau}$. -/
theorem dimH_psiBadlyApproxCube_inter_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : (d : ℝ)⁻¹ < τ)
    (S : Set (Fin d → ℝ)) :
    dimH (psiBadlyApproxCube d (psiPower τ) ∩ S) ≤ ENNReal.ofReal ((d + 1 : ℝ) / (1 + τ)) :=
  (dimH_mono (inter_subset_left.trans (psiBadlyApproxCube_subset_wellApproxCube d _))).trans
    (dimH_wellApproxCube_psiPower_le hd hτ)

/-- Jarník–Besicovitch Hausdorff dimension upper bound for $D_d(\psi_\tau, \phi) \cap S$:
for $d \ge 1$ and $\tau > 1/d$,
$\dim_{\mathrm{H}}(D_d(\psi_\tau, \phi) \cap S) \le \frac{d + 1}{1 + \tau}$. -/
theorem dimH_diffApproxCube_inter_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : (d : ℝ)⁻¹ < τ)
    (φ : ℕ → ℝ) (S : Set (Fin d → ℝ)) :
    dimH (diffApproxCube d (psiPower τ) φ ∩ S) ≤ ENNReal.ofReal ((d + 1 : ℝ) / (1 + τ)) :=
  (dimH_mono (inter_subset_left.trans (diffApproxCube_subset_wellApproxCube d _ _))).trans
    (dimH_wellApproxCube_psiPower_le hd hτ)

/-- The set $\mathrm{Exact}_d(\psi) = \mathcal{W}_d(\psi) \setminus \bigcup_{k \ge 1}
\mathcal{W}_d((1 - k^{-1})\psi)$ of points of exact approximation order $\psi$ in $[0, 1]^d$. -/
noncomputable def exactApproxCube (d : ℕ) (ψ : ℕ → ℝ) : Set (Fin d → ℝ) :=
  wellApproxCube d ψ \ ⋃ k : ℕ, wellApproxCube d (fun q ↦ (1 - 1 / ((k : ℝ) + 1)) * ψ q)

/-- Explicit formula for `exactApproxCube`. -/
theorem exactApproxCube_def (d : ℕ) (ψ : ℕ → ℝ) :
    exactApproxCube d ψ =
      wellApproxCube d ψ \
        ⋃ k : ℕ, wellApproxCube d (fun q ↦ (1 - 1 / ((k : ℝ) + 1)) * ψ q) :=
  rfl

@[simp, grind =]
theorem mem_exactApproxCube_iff {d : ℕ} {ψ : ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ exactApproxCube d ψ ↔
      x ∈ wellApproxCube d ψ ∧
        ∀ k : ℕ, x ∉ wellApproxCube d (fun q ↦ (1 - 1 / ((k : ℝ) + 1)) * ψ q) := by
  simp only [exactApproxCube_def, Set.mem_sdiff, mem_iUnion, not_exists]

/-- Equivalent representation
$\mathrm{Exact}_d(\psi) = \bigcap_{k \ge 1} D_d(\psi, (1 - k^{-1})\psi)$. -/
theorem exactApproxCube_eq_iInter_diffApproxCube (d : ℕ) (ψ : ℕ → ℝ) :
    exactApproxCube d ψ =
      ⋂ k : ℕ, diffApproxCube d ψ (fun q ↦ (1 - 1 / ((k : ℝ) + 1)) * ψ q) := by
  ext x
  simp only [mem_exactApproxCube_iff, mem_iInter, mem_diffApproxCube_iff, forall_and,
    forall_const]

/-- Inclusion $\mathrm{Exact}_d(\psi) \subseteq \mathrm{Bad}_d(\psi)$ (valid for every $\psi$
since the $k = 1$ factor $1 - 1/2 = 1/2$ matches the $k = 1$ factor $1/2$ in
$\mathrm{Bad}_d(\psi)$). -/
theorem exactApproxCube_subset_psiBadlyApproxCube (d : ℕ) (ψ : ℕ → ℝ) :
    exactApproxCube d ψ ⊆ psiBadlyApproxCube d ψ := by
  intro x hx
  rw [mem_exactApproxCube_iff] at hx
  rw [mem_psiBadlyApproxCube_iff]
  refine ⟨hx.1, 1, ?_⟩
  have h1 := hx.2 1
  have hcoeff : (fun q ↦ (1 - 1 / ((1 : ℕ) + 1 : ℝ)) * ψ q) =
      (fun q ↦ (1 / ((1 : ℕ) + 1 : ℝ)) * ψ q) := by
    ext q
    norm_num
  rwa [hcoeff] at h1

end DiffBadExact

/-! ### Dirichlet-Threshold Collapse ($\tau < 1/d$) -/

section SubcriticalCollapse

/-- For $\tau < 1/d$ and any constant $c > 0$, Dirichlet's simultaneous approximation theorem
implies $\mathcal{W}_d(c \psi_\tau) = [0, 1]^d$. -/
theorem wellApproxCube_mul_psiPower_eq_unitCube_of_lt_inv {d : ℕ} {τ c : ℝ}
    (hτ : τ < (d : ℝ)⁻¹) (hc : 0 < c) :
    wellApproxCube d (fun q ↦ c * psiPower τ q) = Icc (0 : Fin d → ℝ) 1 := by
  apply Subset.antisymm (wellApproxCube_subset_unitCube d _)
  intro x hx_cube
  rw [mem_wellApproxCube_iff_infinite_den]
  refine ⟨hx_cube, ?_⟩
  have hδ : 0 < (d : ℝ)⁻¹ - τ := sub_pos.2 hτ
  have htend : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-((d : ℝ)⁻¹ - τ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q₀, hQ₀⟩ := (eventually_atTop.1 (htend.eventually (gt_mem_nhds hc)))
  have hinf := infinite_simultaneousApproximationDenominators_inv_card x
  have hinf_ge : (simultaneousApproximationDenominators x (Fintype.card (Fin d) : ℝ)⁻¹ \
      Iio Q₀).Infinite :=
    hinf.sdiff (finite_lt_nat Q₀)
  refine hinf_ge.mono ?_
  rintro q ⟨hq_mem, hq_ge⟩
  rw [mem_simultaneousApproximationDenominators] at hq_mem
  obtain ⟨hq_pos, p, hp⟩ := hq_mem
  rw [mem_Iio, not_lt] at hq_ge
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  have hq_rpow_lt : (q : ℝ) ^ (-(d : ℝ)⁻¹) < c * (q : ℝ) ^ (-τ) := by
    have hlt := hQ₀ q hq_ge
    have hmul : (q : ℝ) ^ (-((d : ℝ)⁻¹ - τ)) * (q : ℝ) ^ (-τ) < c * (q : ℝ) ^ (-τ) :=
      mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hqR (-τ))
    have hadd : (q : ℝ) ^ (-((d : ℝ)⁻¹ - τ)) * (q : ℝ) ^ (-τ) = (q : ℝ) ^ (-(d : ℝ)⁻¹) := by
      rw [← Real.rpow_add hqR]
      congr 1
      ring
    rwa [hadd] at hmul
  refine ⟨hq_pos, p, fun i ↦ ?_⟩
  have hi : |(q : ℝ) * x i - (p i : ℝ)| < c * psiPower τ q := by
    have hp' : |(q : ℝ) * x i - (p i : ℝ)| ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹) := by
      simpa only [Fintype.card_fin] using hp i
    exact hp'.trans_lt hq_rpow_lt
  have heq : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
    field_simp [hqR.ne']
  rw [heq, abs_div, abs_of_pos hqR, div_lt_div_iff_of_pos_right hqR]
  exact hi

/-- For $\tau < 1/d$, the $\psi_\tau$-badly approximable set is empty:
$\mathrm{Bad}_d(\psi_\tau) = \emptyset$. -/
theorem psiBadlyApproxCube_psiPower_eq_empty_of_lt_inv {d : ℕ} {τ : ℝ}
    (hτ : τ < (d : ℝ)⁻¹) :
    psiBadlyApproxCube d (psiPower τ) = ∅ := by
  ext x
  simp only [mem_psiBadlyApproxCube_iff, mem_empty_iff_false, iff_false, not_and, not_exists,
    not_not]
  intro hx k
  have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
  rw [wellApproxCube_mul_psiPower_eq_unitCube_of_lt_inv hτ hk_pos]
  exact hx.1

end SubcriticalCollapse

/-! ### Benchmark Witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$ -/

section Witnesses

/-- Positive planar witness: $(0, 0) \in \mathcal{W}_2(\psi_2)$. -/
theorem zero_mem_wellApproxCube_fin_two :
    (0 : Fin 2 → ℝ) ∈ wellApproxCube 2 (psiPower 2) := by
  rw [mem_wellApproxCube_iff_infinite_den]
  refine ⟨⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, ?_⟩
  refine Set.infinite_of_forall_exists_gt fun N ↦ ⟨N + 1, ⟨Nat.succ_pos N, 0, fun i ↦ ?_⟩,
    Nat.lt_succ_self N⟩
  simp only [Pi.zero_apply, Int.cast_zero, zero_div, sub_zero, abs_zero]
  exact div_pos (psiPower_pos 2 (Nat.succ_pos N)) (Nat.cast_pos.2 (Nat.succ_pos N))

/-- Negative witness for $\mathrm{Bad}_2(\psi_2)$: $(0, 0) \notin \mathrm{Bad}_2(\psi_2)$ because
$(0, 0) \in \mathcal{W}_2(c \psi_2)$ for every $c > 0$. -/
theorem zero_notMem_psiBadlyApproxCube_fin_two :
    (0 : Fin 2 → ℝ) ∉ psiBadlyApproxCube 2 (psiPower 2) := by
  rw [mem_psiBadlyApproxCube_iff]
  rintro ⟨_, k, hk⟩
  apply hk
  rw [mem_wellApproxCube_iff_infinite_den]
  refine ⟨⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, ?_⟩
  refine Set.infinite_of_forall_exists_gt fun N ↦ ⟨N + 1, ⟨Nat.succ_pos N, 0, fun i ↦ ?_⟩,
    Nat.lt_succ_self N⟩
  simp only [Pi.zero_apply, Int.cast_zero, zero_div, sub_zero, abs_zero]
  have hpos : 0 < (1 / ((k : ℝ) + 1)) * psiPower 2 (N + 1) :=
    mul_pos (by positivity) (psiPower_pos 2 (Nat.succ_pos N))
  exact div_pos hpos (Nat.cast_pos.2 (Nat.succ_pos N))

/-- Negative planar witness in $[0, 1]^2$: $(\sqrt{2} - 1, 0) \notin \mathcal{W}_2(\psi_2)$,
deduced from $(\sqrt{2}, 0) \notin \mathcal{W}_{\mathrm{Fin}\,2}(q \mapsto q^{-2})$ by integer
translation invariance. -/
theorem sqrt_two_sub_one_zero_notMem_wellApproxCube_fin_two :
    ![√2 - 1, (0 : ℝ)] ∉ wellApproxCube 2 (psiPower 2) := by
  intro hmem
  have hmem_psi : ![√2 - 1, (0 : ℝ)] ∈
      psiApproximableSet (Fin 2) (fun q : ℕ ↦ (q : ℝ) ^ (-2 : ℝ)) :=
    (wellApproxCube_subset_psiApproximableSet 2 (psiPower 2) hmem).1
  have htrans : (fun i : Fin 2 ↦ ![√2 - 1, (0 : ℝ)] i + ((![1, 0] : Fin 2 → ℤ) i : ℝ)) =
      ![√2, (0 : ℝ)] := by
    ext i
    fin_cases i <;> simp
  have hmem_sqrt : ![√2, (0 : ℝ)] ∈
      psiApproximableSet (Fin 2) (fun q : ℕ ↦ (q : ℝ) ^ (-2 : ℝ)) := by
    rw [← htrans]
    exact (add_intCast_mem_psiApproximableSet_iff (![1, 0] : Fin 2 → ℤ)).2 hmem_psi
  exact sqrt_two_zero_notMem_psiApproximableSet_fin_two_inv_sq hmem_sqrt

end Witnesses

end Papers.arxiv_2310_01947
