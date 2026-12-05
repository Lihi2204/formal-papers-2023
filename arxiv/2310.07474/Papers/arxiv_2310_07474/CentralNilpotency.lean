module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.GeneralizedNilpotency

/-!
# Central Nilpotency: Canonical Series, Grün's Lemma, and Countable Characterizations

First part of Section 4 (`\label{sec:nilp}`, lines 419–467) of arXiv:2310.07474:
Proposition `\label{prop:centre-commut}` relating finite $c$-series, upper/lower central series,
hypercentrality, additive/multiplicative central series, and solvability; the skew-brace
generalization of Grün's lemma; and Theorem `\label{countablenilp}` characterizing bounded-class
central nilpotency via finitely generated subbraces and central nilpotency / hypercentrality via
countable subbraces.

## Main declarations

- **Proposition `\label{prop:centre-commut}`**:
  `Papers.arxiv_2310_07474.IsFiniteCSeries`,
  `Papers.arxiv_2310_07474.map_quotient_le_center_iff_idealCommutator_le`,
  `Papers.arxiv_2310_07474.IsFiniteCSeries.lowerCentralSeries_le`,
  `Papers.arxiv_2310_07474.IsFiniteCSeries.le_upperCentralSeries`,
  `Papers.arxiv_2310_07474.centralNilpotencyClass_eq_sInf_finiteCSeries`,
  `Papers.arxiv_2310_07474.centralNilpotencyClass_eq_sInf_lowerCentralSeries`,
  `Papers.arxiv_2310_07474.isHypercentral_iff_hypercenter_eq_top`,
  `Papers.arxiv_2310_07474.hypercentralLength_eq_sInf_transfiniteUpperCentral`,
  `Papers.arxiv_2310_07474.transfiniteUpperCentral_hypercentralLength_eq_top`,
  `Papers.arxiv_2310_07474.transfiniteUpperCentral_toAddSubgroup_le`,
  `Papers.arxiv_2310_07474.transfiniteUpperCentral_toSubgroup_le`,
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_groups_nilpotent`,
  `Papers.arxiv_2310_07474.IsHypercentral.groups_hypercentral`,
  `Papers.arxiv_2310_07474.derivedSeries_le_lowerCentralSeries`,
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_isSolvable_and_derivedLength_le`.
- **Grün's lemma generalization**:
  `Papers.arxiv_2310_07474.commutator_lt_top_of_upperCentralSeries_one_lt_two`.
- **Theorem `\label{countablenilp}`**:
  `Papers.arxiv_2310_07474.countable_subbrace_closure`,
  `Papers.arxiv_2310_07474.upperCentralSeries_eq_top_iff_fg`,
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_and_class_le_iff_fg`,
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_iff_countable`,
  `Papers.arxiv_2310_07474.isHypercentral_iff_countable`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - `\label{prop:centre-commut}` (Proposition, lines 419–432):
    `map_quotient_le_center_iff_idealCommutator_le`, `IsFiniteCSeries.lowerCentralSeries_le`,
    `IsFiniteCSeries.le_upperCentralSeries`, `centralNilpotencyClass_eq_sInf_finiteCSeries`,
    `centralNilpotencyClass_eq_sInf_lowerCentralSeries`, `isHypercentral_iff_hypercenter_eq_top`,
    `hypercentralLength_eq_sInf_transfiniteUpperCentral`,
    `transfiniteUpperCentral_hypercentralLength_eq_top`,
    `transfiniteUpperCentral_toAddSubgroup_le`, `transfiniteUpperCentral_toSubgroup_le`,
    `isCentrallyNilpotent_groups_nilpotent`, `IsHypercentral.groups_hypercentral`,
    `derivedSeries_le_lowerCentralSeries`, `isCentrallyNilpotent_isSolvable_and_derivedLength_le`.
  - Theorem (Grün's lemma generalization, lines 439–444):
    `commutator_lt_top_of_upperCentralSeries_one_lt_two`.
  - `\label{countablenilp}` (Theorem, lines 450–467):
    `upperCentralSeries_eq_top_iff_fg`, `isCentrallyNilpotent_and_class_le_iff_fg`,
    `isCentrallyNilpotent_iff_countable`, `isHypercentral_iff_countable`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement Papers.arxiv_2310_07474

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Proposition `\label{prop:centre-commut}`: Canonical Central Series and Relations -/

section PropCentreCommut

section GeneralUniverse

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- A **finite $c$-series** of length $n$ of a skew left brace $A$: a finite chain of ideals
$0 = I_0 \le I_1 \le \dots \le I_n = A$ with every consecutive factor $I_{k+1} / I_k$ central. -/
def IsFiniteCSeries (n : ℕ) (I : Fin (n + 1) → Ideal A) : Prop :=
  I 0 = ⊥ ∧ I ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
    ∀ k : Fin n, Ideal.IsCFactor (I k.succ) (I k.castSucc)

variable (A) in
theorem isFiniteCSeries_def (n : ℕ) (I : Fin (n + 1) → Ideal A) :
    IsFiniteCSeries A n I = (I 0 = ⊥ ∧ I ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
      ∀ k : Fin n, Ideal.IsCFactor (I k.succ) (I k.castSucc)) := by rfl

variable (A) in
@[simp, grind =]
theorem isFiniteCSeries_iff {n : ℕ} {I : Fin (n + 1) → Ideal A} :
    IsFiniteCSeries A n I ↔ I 0 = ⊥ ∧ I ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
      ∀ k : Fin n, Ideal.IsCFactor (I k.succ) (I k.castSucc) := Iff.rfl

/-- **Proposition `\label{prop:centre-commut}` (1)**: for ideals $J \le I$ of $A$,
$I / J \le \zeta(A / J)$ if and only if $[I, A]^A \le J$. -/
theorem map_quotient_le_center_iff_idealCommutator_le (I J : Ideal A) :
    I.map (Ideal.Quotient.mk_surjective J) ≤ center (A ⧸ J.toAddSubgroup) ↔
      idealCommutator I ⊤ ≤ J :=
  map_quotient_le_center_iff I J

/-- **Proposition `\label{prop:centre-commut}` (1)(a)**: along any finite $c$-series $I_0 \le \dots
\le I_n$, $\Gamma_{j+1}(A) \le I_{n-j}$ for all $0 \le j \le n$. -/
theorem IsFiniteCSeries.lowerCentralSeries_le {n : ℕ} {I : Fin (n + 1) → Ideal A}
    (hI : IsFiniteCSeries A n I) :
    ∀ j : ℕ, (hj : j ≤ n) → lowerCentralSeries A j ≤ I ⟨n - j, by omega⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [lowerCentralSeries_zero]
    have htop : I ⟨n - 0, by omega⟩ = ⊤ := by simpa using hI.2.1
    rw [htop]
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    rw [lowerCentralSeries_succ]
    let k : Fin n := ⟨n - (j + 1), by omega⟩
    have hsucc : k.succ = ⟨n - j, by omega⟩ := by ext; simp [k]; omega
    have hcast : k.castSucc = ⟨n - (j + 1), by omega⟩ := rfl
    have hcf := (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hI.2.2 k)).2
    rw [hsucc, hcast] at hcf
    exact (idealCommutator_mono (ih hj') le_rfl).trans hcf

/-- **Proposition `\label{prop:centre-commut}` (1)(a)** (endpoint): $\Gamma_{n+1}(A) = 0$. -/
theorem IsFiniteCSeries.lowerCentralSeries_eq_bot {n : ℕ} {I : Fin (n + 1) → Ideal A}
    (hI : IsFiniteCSeries A n I) : lowerCentralSeries A n = ⊥ := by
  have hle := hI.lowerCentralSeries_le n le_rfl
  have h0 : I ⟨n - n, by omega⟩ = ⊥ := by
    have : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
    rw [this, hI.1]
  exact le_bot_iff.mp (h0 ▸ hle)

/-- **Proposition `\label{prop:centre-commut}` (1)(b)**: along any finite $c$-series $I_0 \le \dots
\le I_n$, $I_j \le \zeta_j(A)$ for all $0 \le j \le n$. -/
theorem IsFiniteCSeries.le_upperCentralSeries {n : ℕ} {I : Fin (n + 1) → Ideal A}
    (hI : IsFiniteCSeries A n I) :
    ∀ j : ℕ, (hj : j ≤ n) → I ⟨j, by omega⟩ ≤ upperCentralSeries A j := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, hI.1, upperCentralSeries_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    let k : Fin n := ⟨j, by omega⟩
    have hcf := (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hI.2.2 k)).2
    have hcom : idealCommutator (I ⟨j + 1, by omega⟩) ⊤ ≤ upperCentralSeries A j :=
      hcf.trans (ih hj')
    have hmap : (I ⟨j + 1, by omega⟩).map
        (Ideal.Quotient.mk_surjective (upperCentralSeries A j)) ≤
        center (A ⧸ (upperCentralSeries A j).toAddSubgroup) :=
      (map_quotient_le_center_iff _ _).mpr hcom
    intro a ha
    rw [upperCentralSeries_succ]
    exact hmap ⟨a, ha, rfl⟩

/-- **Proposition `\label{prop:centre-commut}` (1)(b)** (endpoint): $\zeta_n(A) = A$. -/
theorem IsFiniteCSeries.upperCentralSeries_eq_top {n : ℕ} {I : Fin (n + 1) → Ideal A}
    (hI : IsFiniteCSeries A n I) : upperCentralSeries A n = ⊤ :=
  top_le_iff.mp (hI.2.1 ▸ hI.le_upperCentralSeries n le_rfl)

private lemma upperCentralSeries_eq_top_iff_exists_finiteCSeries (n : ℕ) :
    upperCentralSeries A n = ⊤ ↔ ∃ I : Fin (n + 1) → Ideal A, IsFiniteCSeries A n I := by
  refine ⟨fun hn ↦ ⟨fun k ↦ upperCentralSeries A k.1, upperCentralSeries_zero, hn, fun k ↦
    ⟨le_upperCentralSeries_succ k.1, (map_upperCentralSeries_succ k.1).le⟩⟩,
    fun ⟨_, hI⟩ ↦ hI.upperCentralSeries_eq_top⟩

/-- A skew left brace is centrally nilpotent if and only if it admits a finite $c$-series. -/
theorem isCentrallyNilpotent_iff_exists_finiteCSeries :
    IsCentrallyNilpotent A ↔ ∃ (n : ℕ) (I : Fin (n + 1) → Ideal A), IsFiniteCSeries A n I := by
  rw [isCentrallyNilpotent_iff]
  exact exists_congr (upperCentralSeries_eq_top_iff_exists_finiteCSeries (A := A))

/-- **Proposition `\label{prop:centre-commut}` (1)(c)** (finite $c$-series characterization):
`centralNilpotencyClass A` equals the smallest length of a finite $c$-series of $A$. -/
theorem centralNilpotencyClass_eq_sInf_finiteCSeries :
    centralNilpotencyClass A =
      sInf {n : ℕ | ∃ I : Fin (n + 1) → Ideal A, IsFiniteCSeries A n I} := by
  rw [centralNilpotencyClass_def]; congr 1; ext n
  exact upperCentralSeries_eq_top_iff_exists_finiteCSeries n

/-- **Proposition `\label{prop:centre-commut}` (1)(c)** (lower central series characterization):
`centralNilpotencyClass A` equals the smallest $n$ such that $\Gamma_{n+1}(A) = 0$. -/
theorem centralNilpotencyClass_eq_sInf_lowerCentralSeries :
    centralNilpotencyClass A = sInf {n : ℕ | lowerCentralSeries A n = ⊥} := by
  rw [centralNilpotencyClass_def]; congr 1; ext n
  exact upperCentralSeries_eq_top_iff_lowerCentralSeries_eq_bot n

/-- In a centrally nilpotent skew left brace $A$, $\Gamma_{n_c(A)+1}(A) = 0$. -/
theorem lowerCentralSeries_centralNilpotencyClass_eq_bot [IsCentrallyNilpotent A] :
    lowerCentralSeries A (centralNilpotencyClass A) = ⊥ :=
  (upperCentralSeries_eq_top_iff_lowerCentralSeries_eq_bot _).mp
    upperCentralSeries_centralNilpotencyClass_eq_top

/-- **Proposition `\label{prop:centre-commut}` (4)**: for every $n \in \mathbb{N}$,
$\partial_n(A) \le \Gamma_{n+1}(A)$. -/
theorem derivedSeries_le_lowerCentralSeries (n : ℕ) :
    derivedSeries (⊤ : Ideal A) n ≤ lowerCentralSeries A n := by
  induction n with
  | zero => rw [derivedSeries_zero, lowerCentralSeries_zero]
  | succ n ih =>
    rw [derivedSeries_succ, lowerCentralSeries_succ]
    exact idealCommutator_mono ih (le_top : derivedSeries (⊤ : Ideal A) n ≤ ⊤)

/-- **Proposition `\label{prop:centre-commut}` (4)** (corollaries): every centrally nilpotent
skew left brace is solvable with derived length at most its central nilpotency class. -/
theorem isCentrallyNilpotent_isSolvable_and_derivedLength_le [IsCentrallyNilpotent A] :
    IsSolvable A ∧ derivedLength A ≤ centralNilpotencyClass A := by
  have hbot : derivedSeries (⊤ : Ideal A) (centralNilpotencyClass A) = ⊥ :=
    le_bot_iff.mp ((derivedSeries_le_lowerCentralSeries (centralNilpotencyClass A)).trans
      lowerCentralSeries_centralNilpotencyClass_eq_bot.le)
  exact ⟨(isSolvable_iff A).mpr ⟨centralNilpotencyClass A, hbot⟩,
    derivedLength_le_of_derivedSeries_eq_bot hbot⟩

end GeneralUniverse

section OrdinalUniverse

variable {A : Type u} [SkewLeftBrace A]

private lemma transfiniteUpperCentral_eq_top_iff_exists_ascendingCSeries (μ : Ordinal.{u}) :
    transfiniteUpperCentral A μ = ⊤ ↔
      ∃ I : Ordinal.{u} → Ideal A, IsAscendingCSeries A μ I := by
  refine ⟨fun hμ ↦ ⟨transfiniteUpperCentral A, (isAscendingCSeries_iff (A := A)).mpr
    ⟨transfiniteUpperCentral_mono, transfiniteUpperCentral_zero A, hμ,
      fun α _ ↦ ⟨le_transfiniteUpperCentral_add_one α, ?_⟩,
      fun o _ ho ↦ transfiniteUpperCentral_limit A ho⟩⟩, fun ⟨I, hI⟩ ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; rw [transfiniteUpperCentral_add_one] at ha; exact ha
  · exact top_le_iff.mp
      (((isAscendingCSeries_iff (A := A)).mp hI).2.2.1 ▸ hI.le_transfiniteUpperCentral le_rfl)

/-- **Proposition `\label{prop:centre-commut}` (2)**: a skew left brace $A$ is hypercentral if and
only if its hypercenter equals $A$. -/
theorem isHypercentral_iff_hypercenter_eq_top : IsHypercentral A ↔ hypercenter A = ⊤ := by
  constructor
  · intro hA
    obtain ⟨μ, I, hI⟩ := (isHypercentral_iff A).mp hA
    exact top_le_iff.mp
      ((((isAscendingCSeries_iff (A := A)).mp hI).2.2.1 ▸
        hI.le_transfiniteUpperCentral le_rfl).trans (transfiniteUpperCentral_le_hypercenter μ))
  · intro htop
    obtain ⟨μ, hμ⟩ := exists_transfiniteUpperCentral_eq_hypercenter A
    rw [htop] at hμ
    obtain ⟨I, hI⟩ := (transfiniteUpperCentral_eq_top_iff_exists_ascendingCSeries μ).mp hμ
    exact (isHypercentral_iff A).mpr ⟨μ, I, hI⟩

/-- **Proposition `\label{prop:centre-commut}` (2)** (length characterization): `hypercentralLength`
equals the least ordinal $\alpha$ with $\zeta_\alpha(A) = A$. -/
theorem hypercentralLength_eq_sInf_transfiniteUpperCentral :
    hypercentralLength A = sInf {α : Ordinal.{u} | transfiniteUpperCentral A α = ⊤} := by
  rw [hypercentralLength_def]; congr 1; ext μ
  exact (transfiniteUpperCentral_eq_top_iff_exists_ascendingCSeries μ).symm

/-- **Proposition `\label{prop:centre-commut}` (2)** (attainment): in a hypercentral skew left
brace $A$, $\zeta_{n_c(A)}(A) = A$. -/
theorem transfiniteUpperCentral_hypercentralLength_eq_top (hA : IsHypercentral A) :
    transfiniteUpperCentral A (hypercentralLength A) = ⊤ := by
  rw [hypercentralLength_eq_sInf_transfiniteUpperCentral]
  obtain ⟨μ, I, hI⟩ := (isHypercentral_iff A).mp hA
  exact csInf_mem (s := {α : Ordinal.{u} | transfiniteUpperCentral A α = ⊤})
    ⟨μ, (transfiniteUpperCentral_eq_top_iff_exists_ascendingCSeries μ).mpr ⟨I, hI⟩⟩

/-- **Proposition `\label{prop:centre-commut}` (3)** (additive inclusion): for every ordinal
$\alpha$, $\zeta_\alpha(A) \subseteq Z_\alpha(A, +)$. -/
theorem transfiniteUpperCentral_toAddSubgroup_le (α : Ordinal.{u}) :
    (transfiniteUpperCentral A α).toAddSubgroup.toSubgroup ≤
      groupTransfiniteUpperCentral (Multiplicative A) α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ (transfiniteUpperCentral A α).toAddSubgroup.toSubgroup ≤
      groupTransfiniteUpperCentral (Multiplicative A) α) ?_ ?_ ?_
  · rw [transfiniteUpperCentral_zero, groupTransfiniteUpperCentral_zero, Ideal.toAddSubgroup_bot,
      map_bot]
  · intro β ih x hx
    rw [groupTransfiniteUpperCentral_add_one, Subgroup.mem_upperCentralSeriesStep]
    intro y
    have hx' : x.toAdd ∈ transfiniteUpperCentral A (β + 1) := hx
    have hcomm := (mem_transfiniteUpperCentral_add_one_iff.mp hx').2.2 y.toAdd
    have heq : (⁅x, y⁆ : Multiplicative A).toAdd = x.toAdd + y.toAdd - x.toAdd - y.toAdd := by
      rw [commutatorElement_def]; simp [sub_eq_add_neg, add_assoc]
    exact ih (show (⁅x, y⁆ : Multiplicative A).toAdd ∈ transfiniteUpperCentral A β from
      heq.symm ▸ hcomm)
  · intro o ho ih x hx
    have hx' : x.toAdd ∈ transfiniteUpperCentral A o := hx
    obtain ⟨β, hβ, hxβ⟩ := (mem_transfiniteUpperCentral_limit_iff ho).mp hx'
    exact (mem_groupTransfiniteUpperCentral_limit_iff (Multiplicative A) ho).mpr
      ⟨β, hβ, ih β hβ hxβ⟩

/-- **Proposition `\label{prop:centre-commut}` (3)** (multiplicative inclusion): for every ordinal
$\alpha$, $\zeta_\alpha(A) \subseteq Z_\alpha(A, \cdot)$. -/
theorem transfiniteUpperCentral_toSubgroup_le (α : Ordinal.{u}) :
    (transfiniteUpperCentral A α).toSubgroup ≤ groupTransfiniteUpperCentral A α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ (transfiniteUpperCentral A α).toSubgroup ≤
      groupTransfiniteUpperCentral A α) ?_ ?_ ?_
  · rw [transfiniteUpperCentral_zero, groupTransfiniteUpperCentral_zero, Ideal.toSubgroup_bot]
  · intro β ih a ha
    rw [groupTransfiniteUpperCentral_add_one, Subgroup.mem_upperCentralSeriesStep]
    intro b; apply ih
    let q := Ideal.Quotient.mk (transfiniteUpperCentral A β)
    have hqa : q a ∈ center (A ⧸ (transfiniteUpperCentral A β).toAddSubgroup) := by
      have ha' := ha; rw [Ideal.mem_toSubgroup, transfiniteUpperCentral_add_one] at ha'; exact ha'
    have hcomm : q a * q b = q b * q a := (mem_center_iff.mp hqa).2.2 (q b)
    have h1 : q ⁅a, b⁆ = 1 := by
      rw [commutatorElement_def, q.map_mul, q.map_mul, q.map_mul, q.map_inv, q.map_inv, hcomm]
      group
    exact (Ideal.Quotient.mk_eq_one_iff _).mp h1
  · intro o ho ih a ha
    have ha' : a ∈ transfiniteUpperCentral A o := ha
    obtain ⟨β, hβ, haβ⟩ := (mem_transfiniteUpperCentral_limit_iff ho).mp ha'
    exact (mem_groupTransfiniteUpperCentral_limit_iff A ho).mpr ⟨β, hβ, ih β hβ haβ⟩

/-- **Proposition `\label{prop:centre-commut}` (3)** (centrally nilpotent case): both $(A, +)$ and
$(A, \cdot)$ are nilpotent groups. -/
theorem isCentrallyNilpotent_groups_nilpotent [IsCentrallyNilpotent A] :
    Group.IsNilpotent (Multiplicative A) ∧ Group.IsNilpotent A :=
  ⟨inferInstance, inferInstance⟩

/-- **Proposition `\label{prop:centre-commut}` (3)** (hypercentral case): both $(A, +)$ and
$(A, \cdot)$ are transfinitely hypercentral groups. -/
theorem IsHypercentral.groups_hypercentral (hA : IsHypercentral A) :
    IsTransfinitelyHypercentral (Multiplicative A) ∧ IsTransfinitelyHypercentral A := by
  have hμ := transfiniteUpperCentral_hypercentralLength_eq_top hA
  refine ⟨(isTransfinitelyHypercentral_iff _).mpr ⟨hypercentralLength A, top_le_iff.mp ?_⟩,
    (isTransfinitelyHypercentral_iff _).mpr ⟨hypercentralLength A, top_le_iff.mp ?_⟩⟩
  · have hle := transfiniteUpperCentral_toAddSubgroup_le (A := A) (hypercentralLength A)
    rwa [hμ, Ideal.toAddSubgroup_top, map_top] at hle
  · have hle := transfiniteUpperCentral_toSubgroup_le (A := A) (hypercentralLength A)
    rwa [hμ, Ideal.toSubgroup_top] at hle

end OrdinalUniverse

end PropCentreCommut

/-! ### 2. Generalization of Grün's Lemma -/

section GrunLemma

private lemma group_commutator_lt_top_of_upperCentralSeries_one_lt_two {G : Type*} [Group G]
    (h : Subgroup.upperCentralSeries G 1 < Subgroup.upperCentralSeries G 2) :
    commutator G < ⊤ := by
  by_contra hnot
  have hperf : commutator G = ⊤ := (lt_or_eq_of_le le_top).resolve_left hnot
  apply h.not_ge
  intro x hx
  have hmem : ∀ g : G, x * g * x⁻¹ * g⁻¹ ∈ Subgroup.center G := fun g ↦ by
    rw [← Subgroup.upperCentralSeries_one]
    exact (Subgroup.mem_upperCentralSeries_succ_iff.mp hx) g
  let φ : G →* Subgroup.center G :=
    { toFun := fun g ↦ ⟨x * g * x⁻¹ * g⁻¹, hmem g⟩
      map_one' := Subtype.ext (by change x * 1 * x⁻¹ * 1⁻¹ = 1; group)
      map_mul' := fun g k ↦ Subtype.ext <| by
        change x * (g * k) * x⁻¹ * (g * k)⁻¹ = (x * g * x⁻¹ * g⁻¹) * (x * k * x⁻¹ * k⁻¹)
        have hc : g⁻¹ * (x * k * x⁻¹ * k⁻¹) = (x * k * x⁻¹ * k⁻¹) * g⁻¹ :=
          (Subgroup.mem_center_iff.mp (hmem k)) g⁻¹
        calc x * (g * k) * x⁻¹ * (g * k)⁻¹
            = x * g * x⁻¹ * (x * k * x⁻¹ * k⁻¹) * g⁻¹ := by group
          _ = x * g * x⁻¹ * ((x * k * x⁻¹ * k⁻¹) * g⁻¹) := by rw [mul_assoc]
          _ = x * g * x⁻¹ * (g⁻¹ * (x * k * x⁻¹ * k⁻¹)) := by rw [hc]
          _ = (x * g * x⁻¹ * g⁻¹) * (x * k * x⁻¹ * k⁻¹) := by group }
  have hcomm_le : commutator G ≤ φ.ker :=
    Subgroup.commutator_le.mpr fun a _ b _ ↦ by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      apply Subtype.ext
      have hba : (φ a : G) * (φ b : G) = (φ b : G) * (φ a : G) :=
        (Subgroup.mem_center_iff.mp (φ b).2) (φ a)
      change (φ a : G) * (φ b : G) * (φ a : G)⁻¹ * (φ b : G)⁻¹ = 1
      rw [hba]; group
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro g
  have hg : g ∈ φ.ker := hcomm_le (hperf ▸ Subgroup.mem_top g)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))

/-- **Theorem (Grün's lemma generalization, lines 439–444)**: if $\zeta_1(A) < \zeta_2(A)$, then
either $[A, A]_+ < A$ or $[A, A]_\cdot < A$. -/
theorem commutator_lt_top_of_upperCentralSeries_one_lt_two {A : Type u} [SkewLeftBrace A]
    (h : upperCentralSeries A 1 < upperCentralSeries A 2) :
    commutator (Multiplicative A) < ⊤ ∨ commutator A < ⊤ := by
  by_contra hnot
  push Not at hnot
  have hadd_top : commutator (Multiplicative A) = ⊤ := (lt_or_eq_of_le le_top).resolve_left hnot.1
  have hmul_top : commutator A = ⊤ := (lt_or_eq_of_le le_top).resolve_left hnot.2
  have hZadd : Subgroup.upperCentralSeries (Multiplicative A) 2 ≤
      Subgroup.upperCentralSeries (Multiplicative A) 1 := by
    by_contra hlt
    have hstrict : Subgroup.upperCentralSeries (Multiplicative A) 1 <
        Subgroup.upperCentralSeries (Multiplicative A) 2 :=
      lt_of_le_of_ne (Subgroup.upperCentralSeries_mono (Multiplicative A) (by decide))
        fun heq ↦ hlt heq.symm.le
    exact (group_commutator_lt_top_of_upperCentralSeries_one_lt_two hstrict).ne hadd_top
  have hZmul : Subgroup.upperCentralSeries A 2 ≤ Subgroup.upperCentralSeries A 1 := by
    by_contra hlt
    have hstrict : Subgroup.upperCentralSeries A 1 < Subgroup.upperCentralSeries A 2 :=
      lt_of_le_of_ne (Subgroup.upperCentralSeries_mono A (by decide)) fun heq ↦ hlt heq.symm.le
    exact (group_commutator_lt_top_of_upperCentralSeries_one_lt_two hstrict).ne hmul_top
  obtain ⟨c, hc2, hc1⟩ := IsConcreteLE.exists_of_lt h
  have hc_add : ∀ b : A, c + b = b + c := by
    have hmem2 : Multiplicative.ofAdd c ∈ Subgroup.upperCentralSeries (Multiplicative A) 2 := by
      have hle := transfiniteUpperCentral_toAddSubgroup_le (A := A) (2 : ℕ)
      rw [transfiniteUpperCentral_natCast, groupTransfiniteUpperCentral_natCast] at hle
      exact hle hc2
    have hmem1 : Multiplicative.ofAdd c ∈ Subgroup.center (Multiplicative A) := by
      rw [← Subgroup.upperCentralSeries_one]; exact hZadd hmem2
    intro b
    have hEq := (Subgroup.mem_center_iff.mp hmem1) (Multiplicative.ofAdd b)
    exact (congrArg Multiplicative.toAdd hEq).symm
  have hc_mul : ∀ b : A, c * b = b * c := by
    have hmem2 : c ∈ Subgroup.upperCentralSeries A 2 := by
      have hle := transfiniteUpperCentral_toSubgroup_le (A := A) (2 : ℕ)
      rw [transfiniteUpperCentral_natCast, groupTransfiniteUpperCentral_natCast] at hle
      exact hle hc2
    have hmem1 : c ∈ Subgroup.center A := by
      rw [← Subgroup.upperCentralSeries_one]; exact hZmul hmem2
    intro b; exact ((Subgroup.mem_center_iff.mp hmem1) b).symm
  have hstar_mem : ∀ b : A, star c b ∈ center A := fun b ↦ by
    rw [← upperCentralSeries_one]
    exact (mem_upperCentralSeries_succ_iff.mp hc2).1 b
  let φ : Multiplicative A →* Multiplicative (center A) :=
    { toFun := fun b ↦ Multiplicative.ofAdd (⟨star c b.toAdd, hstar_mem b.toAdd⟩ : center A)
      map_one' := by
        apply Multiplicative.toAdd.injective; apply Subtype.ext; exact star_zero_right c
      map_mul' := fun b₁ b₂ ↦ by
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        change star c (b₁.toAdd + b₂.toAdd) = star c b₁.toAdd + star c b₂.toAdd
        rw [star_add c b₁.toAdd b₂.toAdd]
        have hcomm : star c b₂.toAdd + b₁.toAdd = b₁.toAdd + star c b₂.toAdd :=
          (mem_center_iff.mp (hstar_mem b₂.toAdd)).2.1 b₁.toAdd
        rw [add_assoc, ← hcomm, ← add_assoc, add_sub_cancel_right] }
  have hcomm_le : commutator (Multiplicative A) ≤ φ.ker :=
    Subgroup.commutator_le.mpr fun a _ b _ ↦ by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      have hba : φ a * φ b = φ b * φ a := by
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        exact (mem_center_iff.mp (φ a).toAdd.2).2.1 (φ b).toAdd.1
      rw [hba]; group
  have hstar_zero : ∀ b : A, star c b = 0 := fun b ↦ by
    have hb : Multiplicative.ofAdd b ∈ φ.ker := hcomm_le (hadd_top ▸ Subgroup.mem_top _)
    exact congrArg (fun z : Multiplicative (center A) ↦ z.toAdd.1) (MonoidHom.mem_ker.mp hb)
  apply hc1
  rw [upperCentralSeries_one, mem_center_iff]
  exact ⟨fun b ↦ by rw [← sub_eq_zero, ← star_eq_lambdaFun_sub]; exact hstar_zero b,
    hc_add, hc_mul⟩

end GrunLemma

/-! ### 3. Theorem `\label{countablenilp}`: Finitely Generated and Countable Characterizations -/

section CountableNilpotency

private def bracketOp {A : Type*} [SkewLeftBrace A] : Fin 3 → A → A → A
  | ⟨0, _⟩, u, v => star u v
  | ⟨1, _⟩, u, v => u + v - u - v
  | ⟨2, _⟩, u, v => ⁅u, v⁆

private lemma map_bracketOp {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (op : Fin 3) (u v : A) :
    f (bracketOp op u v) = bracketOp op (f u) (f v) := by
  fin_cases op
  · exact f.map_star u v
  · simp [bracketOp, f.map_sub, f.map_add]
  · simp [bracketOp, commutatorElement_def, f.map_mul, f.map_inv]

private lemma map_foldl_bracketOp {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (a : A) (l : List (Fin 3 × A)) :
    f (l.foldl (fun x p ↦ bracketOp p.1 x p.2) a) =
      (l.map fun p ↦ (p.1, f p.2)).foldl (fun x p ↦ bracketOp p.1 x p.2) (f a) := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, List.map_cons, ih, map_bracketOp]

private lemma mem_center_iff_bracketOp {A : Type*} [SkewLeftBrace A] {a : A} :
    a ∈ center A ↔ ∀ (op : Fin 3) (b : A), bracketOp op a b = 0 := by
  rw [mem_center_iff]
  constructor
  · intro ⟨h1, h2, h3⟩ op b
    fin_cases op
    · rw [bracketOp, star_eq_lambdaFun_sub, h1 b, sub_self]
    · rw [bracketOp, h2 b, add_sub_cancel_right, sub_self]
    · rw [bracketOp, commutatorElement_def, h3 b, ← one_eq_zero]; group
  · intro h
    have hstar : ∀ b : A, star a b = 0 := h 0
    have hadd : ∀ b : A, a + b = b + a := fun b ↦ by
      have h0 : a + b - a - b = 0 := h 1 b
      exact (sub_add_cancel (a + b) a).symm.trans (congrArg (· + a) (sub_eq_zero.mp h0))
    have hmul : ∀ b : A, a * b = b * a := fun b ↦ by
      have h0 : ⁅a, b⁆ = 1 := by rw [one_eq_zero]; exact h 2 b
      exact mul_inv_eq_one.mp (by simpa [commutatorElement_def, mul_assoc] using h0)
    exact ⟨fun b ↦ by rw [← sub_eq_zero, ← star_eq_lambdaFun_sub]; exact hstar b, hadd, hmul⟩

private lemma mem_transfiniteUpperCentral_add_one_iff_bracketOp {A : Type u} [SkewLeftBrace A]
    {α : Ordinal.{u}} {a : A} :
    a ∈ transfiniteUpperCentral A (α + 1) ↔
      ∀ (op : Fin 3) (b : A), bracketOp op a b ∈ transfiniteUpperCentral A α := by
  rw [transfiniteUpperCentral_add_one]
  let q := Ideal.Quotient.mk (transfiniteUpperCentral A α)
  change q a ∈ center (A ⧸ (transfiniteUpperCentral A α).toAddSubgroup) ↔ _
  rw [mem_center_iff_bracketOp]
  constructor
  · intro h op b
    exact (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [map_bracketOp]; exact h op (q b))
  · intro h op y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (transfiniteUpperCentral A α) y
    rw [← map_bracketOp]
    exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h op b)

private lemma mem_upperCentralSeries_succ_iff_bracketOp {A : Type*} [SkewLeftBrace A]
    {n : ℕ} {a : A} :
    a ∈ upperCentralSeries A (n + 1) ↔
      ∀ (op : Fin 3) (b : A), bracketOp op a b ∈ upperCentralSeries A n := by
  rw [upperCentralSeries_succ]
  let q := Ideal.Quotient.mk (upperCentralSeries A n)
  change q a ∈ center (A ⧸ (upperCentralSeries A n).toAddSubgroup) ↔ _
  rw [mem_center_iff_bracketOp]
  constructor
  · intro h op b
    exact (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [map_bracketOp]; exact h op (q b))
  · intro h op y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (upperCentralSeries A n) y
    rw [← map_bracketOp]
    exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h op b)

private lemma mem_upperCentralSeries_iff_foldl_bracketOp {A : Type*} [SkewLeftBrace A]
    {c : ℕ} {a : A} :
    a ∈ upperCentralSeries A c ↔
      ∀ l : List (Fin 3 × A), l.length = c →
        l.foldl (fun x p ↦ bracketOp p.1 x p.2) a = 0 := by
  induction c generalizing a with
  | zero =>
    rw [upperCentralSeries_zero, Ideal.mem_bot]
    exact ⟨fun ha l hl ↦ by rw [List.length_eq_zero_iff.mp hl]; exact ha,
      fun h ↦ h [] rfl⟩
  | succ c ih =>
    rw [mem_upperCentralSeries_succ_iff_bracketOp]
    constructor
    · intro h l hl
      cases l with
      | nil => simp at hl
      | cons p l' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        exact (ih.mp (h p.1 p.2)) l' hl
    · intro h op b
      exact ih.mpr fun l hl ↦ h ((op, b) :: l) (by simp [hl])

/-- A countable subset of a skew left brace generates a countable subbrace. -/
theorem countable_subbrace_closure {A : Type*} [SkewLeftBrace A] {X : Set A} (hX : X.Countable) :
    Set.Countable (Subbrace.closure X : Set A) := by
  let step : Set A → Set A := fun S ↦
    S ∪ Set.image2 (· + ·) S S ∪ (Neg.neg '' S) ∪ Set.image2 (· * ·) S S ∪ (Inv.inv '' S)
  let T : ℕ → Set A := Nat.rec (insert 0 X) fun _ S ↦ step S
  have hT_sub : ∀ n : ℕ, T n ⊆ T (n + 1) := fun n x hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hT_mono : Monotone T := monotone_nat_of_le_succ hT_sub
  have hT_cnt : ∀ n : ℕ, (T n).Countable := fun n ↦ by
    induction n with
    | zero => exact hX.insert 0
    | succ n ih =>
      exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union
        (ih.image2 ih _)).union (ih.image _)
  let U : Subbrace A :=
    { carrier := ⋃ n : ℕ, T n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_insert 0 X⟩
      add_mem' := fun {a b} ha hb ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨a, hT_mono (le_max_left m n) hm, b, hT_mono (le_max_right m n) hn, rfl⟩
      neg_mem' := fun {a} ha ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨a, hn, rfl⟩))⟩
      mul_mem' := fun {a b} ha hb ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ?_)⟩
        exact ⟨a, hT_mono (le_max_left m n) hm, b, hT_mono (le_max_right m n) hn, rfl⟩
      inv_mem' := fun {a} ha ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩ }
  have hle : Subbrace.closure X ≤ U :=
    Subbrace.closure_le.mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem 0 hx⟩
  exact (Set.countable_iUnion hT_cnt).mono hle

private lemma upperCentralSeries_eq_top_subbrace {A : Type*} [SkewLeftBrace A] {c : ℕ}
    (hc : upperCentralSeries A c = ⊤) (S : Subbrace A) : upperCentralSeries S c = ⊤ := by
  rw [eq_top_iff]; intro a _
  rw [mem_upperCentralSeries_iff_foldl_bracketOp]
  intro l hl
  apply S.subtype_injective
  rw [S.subtype.map_zero, map_foldl_bracketOp]
  exact (mem_upperCentralSeries_iff_foldl_bracketOp.mp (hc ▸ Ideal.mem_top a.1))
    (l.map fun p ↦ (p.1, p.2.1)) (by simp [hl])

/-- **Theorem `\label{countablenilp}` (1)** (`upperCentralSeries` form): $\zeta_c(A) = A$ if and
only if $\zeta_c(S) = S$ for every finitely generated subbrace $S$ of $A$. -/
theorem upperCentralSeries_eq_top_iff_fg {A : Type*} [SkewLeftBrace A] (c : ℕ) :
    upperCentralSeries A c = ⊤ ↔
      ∀ S : Subbrace A, IsFGSubbrace S → upperCentralSeries S c = ⊤ := by
  classical
  refine ⟨fun hc S _ ↦ upperCentralSeries_eq_top_subbrace hc S, fun hfg ↦ eq_top_iff.mpr fun a _ ↦
    mem_upperCentralSeries_iff_foldl_bracketOp.mpr fun l hl ↦ ?_⟩
  let s : Finset A := insert a (l.map Prod.snd).toFinset
  let S : Subbrace A := Subbrace.closure (s : Set A)
  have haS : a ∈ S := Subbrace.subset_closure (by simp [s])
  have hmem : ∀ p ∈ l, p.2 ∈ S := fun p hp ↦
    Subbrace.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hp))))
  let l' : List (Fin 3 × S) := l.attach.map fun ⟨p, hp⟩ ↦ (p.1, ⟨p.2, hmem p hp⟩)
  have hlen : l'.length = c := by simp [l', hl]
  have hmap : l'.map (fun p ↦ (p.1, S.subtype p.2)) = l := by
    simpa [l', List.map_map, Function.comp_def, Subbrace.subtype_apply] using
      List.attach_map_subtype_val l
  have hS : upperCentralSeries S c = ⊤ := hfg S (isFGSubbrace_iff.mpr ⟨s, rfl⟩)
  have h0 := (mem_upperCentralSeries_iff_foldl_bracketOp.mp
    (hS ▸ Ideal.mem_top (⟨a, haS⟩ : S))) l' hlen
  have h1 := congrArg S.subtype h0
  rw [map_foldl_bracketOp, S.subtype.map_zero, hmap] at h1
  exact h1

/-- **Theorem `\label{countablenilp}` (1)**: $A$ is centrally nilpotent of class at most $c$ if and
only if every finitely generated subbrace of $A$ is centrally nilpotent of class at most $c$. -/
theorem isCentrallyNilpotent_and_class_le_iff_fg {A : Type u} [SkewLeftBrace A] (c : ℕ) :
    (IsCentrallyNilpotent A ∧ centralNilpotencyClass A ≤ c) ↔
      ∀ S : Subbrace A, IsFGSubbrace S →
        IsCentrallyNilpotent S ∧ centralNilpotencyClass S ≤ c := by
  have hiff : ∀ {B : Type u} [SkewLeftBrace B],
      (IsCentrallyNilpotent B ∧ centralNilpotencyClass B ≤ c) ↔ upperCentralSeries B c = ⊤ :=
    fun {B} _ ↦
      ⟨fun ⟨hB, hle⟩ ↦ top_le_iff.mp ((@upperCentralSeries_centralNilpotencyClass_eq_top B _ hB) ▸
          upperCentralSeries_mono hle),
       fun hc ↦ ⟨⟨c, hc⟩, centralNilpotencyClass_le_of_upperCentralSeries_eq_top hc⟩⟩
  rw [hiff, upperCentralSeries_eq_top_iff_fg]
  exact forall₂_congr fun _ _ ↦ hiff.symm

/-- **Theorem `\label{countablenilp}` (2)**: a skew left brace $A$ is centrally nilpotent if and
only if every countable subbrace of $A$ is centrally nilpotent. -/
theorem isCentrallyNilpotent_iff_countable {A : Type*} [SkewLeftBrace A] :
    IsCentrallyNilpotent A ↔
      ∀ S : Subbrace A, Set.Countable (S : Set A) → IsCentrallyNilpotent S := by
  classical
  refine ⟨fun hA S _ ↦ @instIsCentrallyNilpotentSubtype A _ hA S, fun hcnt ↦ ?_⟩
  by_contra hnot
  have hex : ∀ c : ℕ, ∃ s : Finset A, upperCentralSeries (Subbrace.closure (s : Set A)) c ≠ ⊤ := by
    intro c
    have hnotc : upperCentralSeries A c ≠ ⊤ := fun hc ↦ hnot ⟨c, hc⟩
    rw [ne_eq, upperCentralSeries_eq_top_iff_fg] at hnotc
    push Not at hnotc
    obtain ⟨S, hSfg, hSne⟩ := hnotc
    obtain ⟨s, rfl⟩ := isFGSubbrace_iff.mp hSfg
    exact ⟨s, hSne⟩
  choose s hs using hex
  let X : Set A := ⋃ c : ℕ, (s c : Set A)
  let C : Subbrace A := Subbrace.closure X
  have hX_cnt : X.Countable := Set.countable_iUnion fun c ↦ (s c).countable_toSet
  have hC_nil : IsCentrallyNilpotent C := hcnt C (countable_subbrace_closure hX_cnt)
  obtain ⟨d, hd⟩ := (isCentrallyNilpotent_iff C).mp hC_nil
  have hBd_le : Subbrace.closure (s d : Set A) ≤ C :=
    Subbrace.closure_mono (Set.subset_iUnion (fun c ↦ (s c : Set A)) d)
  let B' : Subbrace C := (Subbrace.closure (s d : Set A)).comap C.subtype
  have hB'_top : upperCentralSeries B' d = ⊤ := upperCentralSeries_eq_top_subbrace hd B'
  let f : SkewLeftBraceHom B' (Subbrace.closure (s d : Set A)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, hBd_le hx⟩, hx⟩, rfl⟩
  apply hs d
  refine top_le_iff.mp (le_trans ?_ (map_upperCentralSeries_le hf_surj d))
  intro y _; obtain ⟨x, rfl⟩ := hf_surj y; exact ⟨x, hB'_top ▸ Ideal.mem_top x, rfl⟩

/-- **Theorem `\label{countablenilp}` (3)**: a skew left brace $A$ is hypercentral if and only if
every countable subbrace of $A$ is hypercentral. -/
theorem isHypercentral_iff_countable {A : Type u} [SkewLeftBrace A] :
    IsHypercentral A ↔ ∀ S : Subbrace A, Set.Countable (S : Set A) → IsHypercentral S := by
  classical
  refine ⟨fun hA S _ ↦ hA.subbrace S, fun hcnt ↦ ?_⟩
  by_contra hnot
  let H : Ideal A := hypercenter A
  have hH_ne : H ≠ ⊤ := fun htop ↦ hnot (isHypercentral_iff_hypercenter_eq_top.mpr htop)
  let Q : Type u := A ⧸ H.toAddSubgroup
  let q : SkewLeftBraceHom A Q := Ideal.Quotient.mk H
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective H
  have hQ_center : center Q = ⊥ := center_quotient_hypercenter_eq_bot A
  have hQ_nontriv : ∃ x : Q, x ≠ 0 := by
    by_contra hall; push Not at hall
    apply hH_ne; rw [eq_top_iff]; intro a _
    exact (Ideal.Quotient.mk_eq_zero_iff H).mp (hall (q a))
  obtain ⟨x₀, hx₀⟩ := hQ_nontriv
  have hstep : ∀ u : Q, u ≠ 0 → ∃ (op : Fin 3) (a : Q), bracketOp op u a ≠ 0 := fun u hu ↦ by
    by_contra hall; push Not at hall
    have hmem : u ∈ center Q := mem_center_iff_bracketOp.mpr hall
    rw [hQ_center, Ideal.mem_bot] at hmem
    exact hu hmem
  let stepFn : {u : Q // u ≠ 0} → Fin 3 × Q × {u : Q // u ≠ 0} := fun u ↦
    let op := (hstep u.1 u.2).choose
    let a := (hstep u.1 u.2).choose_spec.choose
    (op, a, ⟨bracketOp op u.1 a, (hstep u.1 u.2).choose_spec.choose_spec⟩)
  let b : ℕ → {u : Q // u ≠ 0} := Nat.rec ⟨x₀, hx₀⟩ fun _ u ↦ (stepFn u).2.2
  let opSeq : ℕ → Fin 3 := fun n ↦ (stepFn (b n)).1
  let aSeq : ℕ → Q := fun n ↦ (stepFn (b n)).2.1
  have hb_succ : ∀ n : ℕ, (b (n + 1)).1 = bracketOp (opSeq n) (b n).1 (aSeq n) := fun _ ↦ rfl
  let Y : Set Q := Set.range (fun n ↦ (b n).1) ∪ Set.range aSeq
  have hY_cnt : Y.Countable := (Set.countable_range _).union (Set.countable_range _)
  let S : Subbrace Q := Subbrace.closure Y
  let lift : Q → A := Function.surjInv hq_surj
  let C : Subbrace A := Subbrace.closure (lift '' Y)
  have hC_hyp : IsHypercentral C := hcnt C (countable_subbrace_closure (hY_cnt.image lift))
  have hmap : C.map q = S := by
    rw [map_subbrace_closure]; congr 1; ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y', hy', rfl⟩, hEq⟩ ↦ hEq ▸ (Function.surjInv_eq hq_surj y').symm ▸ hy',
      fun hy ↦ ⟨lift y, ⟨y, hy, rfl⟩, Function.surjInv_eq hq_surj y⟩⟩
  let φ : SkewLeftBraceHom C S :=
    { toFun := fun x ↦ ⟨q x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext q.map_zero, map_add' := fun x y ↦ Subtype.ext (q.map_add x.1 y.1)
      map_one' := Subtype.ext q.map_one, map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.1 y.1) }
  have hS_hyp : IsHypercentral S :=
    hC_hyp.of_surjective φ fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := (Subbrace.mem_map).mp (hmap.symm ▸ hy)
      exact ⟨⟨x, hx⟩, rfl⟩
  have hbS : ∀ n : ℕ, (b n).1 ∈ S := fun n ↦
    Subbrace.subset_closure (Or.inl ⟨n, rfl⟩)
  have haS : ∀ n : ℕ, aSeq n ∈ S := fun n ↦
    Subbrace.subset_closure (Or.inr ⟨n, rfl⟩)
  let bS : ℕ → S := fun n ↦ ⟨(b n).1, hbS n⟩
  let aS : ℕ → S := fun n ↦ ⟨aSeq n, haS n⟩
  have hne_ord : ∀ n : ℕ,
      {β : Ordinal.{u} | bS n ∈ transfiniteUpperCentral S β}.Nonempty := fun n ↦ by
    have hmem : bS n ∈ hypercenter S :=
      isHypercentral_iff_hypercenter_eq_top.mp hS_hyp ▸ Ideal.mem_top (bS n)
    exact mem_hypercenter_iff.mp hmem
  let α : ℕ → Ordinal.{u} := fun n ↦ sInf {β : Ordinal.{u} | bS n ∈ transfiniteUpperCentral S β}
  have hdec : ∀ n : ℕ, α (n + 1) < α n := fun n ↦ by
    have hmem : bS n ∈ transfiniteUpperCentral S (α n) := csInf_mem (hne_ord n)
    rcases ordinal_zero_or_succ_or_limit (α n) with h0 | ⟨δ, hδ⟩ | hlim
    · rw [h0, transfiniteUpperCentral_zero, Ideal.mem_bot] at hmem
      exact ((b n).2 (congrArg Subtype.val hmem)).elim
    · rw [hδ, mem_transfiniteUpperCentral_add_one_iff_bracketOp] at hmem
      have hnext : bS (n + 1) = bracketOp (opSeq n) (bS n) (aS n) := by
        apply S.subtype_injective
        rw [map_bracketOp]; exact hb_succ n
      have hmem' : bS (n + 1) ∈ transfiniteUpperCentral S δ := hnext ▸ hmem (opSeq n) (aS n)
      have hle : α (n + 1) ≤ δ :=
        csInf_le' (s := {β : Ordinal.{u} | bS (n + 1) ∈ transfiniteUpperCentral S β}) hmem'
      exact lt_of_le_of_lt hle (hδ ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ))
    · obtain ⟨β, hβ, hmemβ⟩ := (mem_transfiniteUpperCentral_limit_iff hlim).mp hmem
      exact (hβ.not_ge (csInf_le'
        (s := {γ : Ordinal.{u} | bS n ∈ transfiniteUpperCentral S γ}) hmemβ)).elim
  obtain ⟨n, hn⟩ := csInf_mem (Set.range_nonempty α)
  exact (hdec n).not_ge (hn ▸ csInf_le' (s := Set.range α) ⟨n + 1, rfl⟩)

end CountableNilpotency

end Papers.arxiv_2310_07474
