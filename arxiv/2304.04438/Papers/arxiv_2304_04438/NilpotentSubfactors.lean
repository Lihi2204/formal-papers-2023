module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04438.NilpotentIsolators

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Section 4.1: Subfactors, Induced Factor Morphisms, Abels' Formula, and Quotient Reductions

Formalizes Section 4.1 (`main.tex`, lines 382–647) of Charlotte
Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued maps on nilmanifolds*
(`arXiv:2304.04438v1`), proved completely in Lean with standard Lean axioms.

## Main declarations

- `example_int_zmultiples_div`: **Example 4.1** on `ℤ` with `H = (d * m)ℤ`.
- `lcsIsolator_subgroup_eq_subgroupOf`, `lcsSubfactor`, `lcsFactorSubgroupMulEquivSubfactor`:
  **Lemma 4.2** ($H_i = H \cap N_i$, $H_i \leq_f N_i$, $H_i/H_{i+1} \cong H_i N_{i+1}/N_{i+1}$).
- `map_mem_lcsIsolator`, `lcsInducedHom`: **Lemma 4.3** (induced factor morphisms $\phi_i$).
- `reidemeisterNumber_matrix_range_eq`, `ratMatrix_mul_intMatrix_integral`,
  `existsUnique_lcsMatrix_and_reidemeisterNumber`: **Proposition 4.4**, **Remark 4.5**, and
  **Remark 4.6**.
- `reidemeisterNumber_diagram_le`, `reidemeisterNumber_diagram_eq_top_of_quotient`,
  `reidemeisterNumber_diagram_eq_top_of_ker`: **Lemma 4.7** (Gonçalves–Wong comparison).
- `HasEigenvalueOne`, `hasEigenvalueOne_lcsInducedHom_iff_reidemeisterNumber_eq_top`,
  `exists_hasEigenvalueOne_lcsInducedHom_of_infinite_fixedPoints`: **Lemma 4.9**.
- `lcsTopQuotient`, `lcsQuotientSubgroup`, `lcsQuotientHom`,
  `map_lcsIsolator_lcsTopQuotient`, `map_lcsIsolator_lcsQuotientSubgroup`: **Lemma 4.10**.
- `reidemeisterNumber_lcsInducedHom_lcsQuotientHom`: **Lemma 4.11**.
-/

public section

namespace Papers.arxiv_2304_04438

open Subgroup ENNReal
open scoped commutatorElement Matrix

/-! ### 1. Example 4.1 and Lemma 4.2
($H_i = H \cap N_i$, $H_i / H_{i+1} \cong H_i N_{i+1} / N_{i+1}$) -/

section ExampleAndSubgroups

/-- **Example 4.1** (`arXiv:2304.04438v1`, `\label{simple example}`, p. 8): on `ℤ`, for
`H = (d * m)ℤ` (`d, m > 0`) and `φ(z) = z / m`, $R(\phi) = \infty$ if $m = 1$ and $dm - d$
otherwise. -/
theorem example_int_zmultiples_div (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    let n : ℤ := (d * m : ℕ)
    let H : AddSubgroup ℤ := AddSubgroup.zmultiples n
    let φ : H →+ ℤ :=
      { toFun := fun z ↦ z.1 / (m : ℤ)
        map_zero' := Int.zero_ediv _
        map_add' := fun z₁ z₂ ↦ by
          obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp z₁.2
          obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp z₂.2
          have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
          have h1 : z₁.1 = (m : ℤ) * (k₁ * d) := by rw [← hk₁]; push_cast [n]; ring
          have h2 : z₂.1 = (m : ℤ) * (k₂ * d) := by rw [← hk₂]; push_cast [n]; ring
          have h12 : (z₁ + z₂).1 = (m : ℤ) * ((k₁ + k₂) * d) := by
            change z₁.1 + z₂.1 = _; rw [h1, h2]; ring
          rw [h1, h2, h12, Int.mul_ediv_cancel_left _ hm0, Int.mul_ediv_cancel_left _ hm0,
            Int.mul_ediv_cancel_left _ hm0]; ring }
    AddGroup.reidemeisterNumber φ = if m = 1 then ⊤ else ((d * m - d : ℕ) : ℕ∞) :=
  Group.reidemeisterNumber_int_zmultiples_div d m hd hm

private lemma map_lowerCentralFiltration_le' {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : G₁ →* G₂) : ∀ i : ℕ,
    (Group.lowerCentralFiltration G₁ i).map ψ ≤ Group.lowerCentralFiltration G₂ i
  | 0 => by simp
  | i + 1 => by
    rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
      Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono i le_top

private lemma map_lowerCentralFiltration_eq_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : G₁ →* G₂) (hsurj : Function.Surjective ψ) : ∀ i : ℕ,
    (Group.lowerCentralFiltration G₁ i).map ψ = Group.lowerCentralFiltration G₂ i
  | 0 => by
    rw [Group.lowerCentralFiltration_zero, Group.lowerCentralFiltration_zero,
      Subgroup.map_top_of_surjective _ hsurj]
  | i + 1 => by
    have htop : (⊤ : Subgroup G₁).map ψ = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ let ⟨x, hx⟩ := hsurj y; ⟨x, trivial, hx⟩
    rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
      Subgroup.map_lowerCentralSeries, htop]

private lemma lowerCentralFiltration_succ_of_pos {G : Type*} [Group G] {i : ℕ} (hi : 1 ≤ i) :
    Group.lowerCentralFiltration G (i + 1) =
      ⁅(⊤ : Subgroup G), Group.lowerCentralFiltration G i⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
    Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]

private lemma commutator_pow_right_of_comm_center {Q : Type*} [Group Q] {a b : Q}
    (hc : ⁅a, b⁆ ∈ Subgroup.center Q) : ∀ r : ℕ, ⁅a, b ^ r⁆ = ⁅a, b⁆ ^ r
  | 0 => by simp
  | r + 1 => by
    have hconj : a * b ^ r * a⁻¹ = ⁅a, b ^ r⁆ * b ^ r := by simp [commutatorElement_def]
    have hconj1 : a * b * a⁻¹ = ⁅a, b⁆ * b := by simp [commutatorElement_def]
    have hcomm : Commute ⁅a, b⁆ (b ^ r) := (Subgroup.mem_center_iff.mp hc (b ^ r)).symm
    calc ⁅a, b ^ (r + 1)⁆ = a * (b ^ r * b) * a⁻¹ * (b ^ r * b)⁻¹ := by
          simp only [commutatorElement_def, pow_succ]
      _ = (a * b ^ r * a⁻¹) * (a * b * a⁻¹) * b⁻¹ * (b ^ r)⁻¹ := by group
      _ = ⁅a, b ^ r⁆ * b ^ r * (⁅a, b⁆ * b) * b⁻¹ * (b ^ r)⁻¹ := by rw [hconj, hconj1]
      _ = ⁅a, b ^ r⁆ * (b ^ r * ⁅a, b⁆) * (b ^ r)⁻¹ := by group
      _ = ⁅a, b ^ r⁆ * (⁅a, b⁆ * b ^ r) * (b ^ r)⁻¹ := by rw [← hcomm.eq]
      _ = ⁅a, b ^ r⁆ * ⁅a, b⁆ := by group
      _ = ⁅a, b⁆ ^ (r + 1) := by rw [commutator_pow_right_of_comm_center hc r, pow_succ]

private lemma commutator_pow_left_of_forall_center {Q : Type*} [Group Q] {b : Q}
    (hc : ∀ u : Q, ⁅u, b⁆ ∈ Subgroup.center Q) (a : Q) : ∀ r : ℕ, ⁅a ^ r, b⁆ = ⁅a, b⁆ ^ r
  | 0 => by simp
  | r + 1 => by
    calc ⁅a ^ (r + 1), b⁆ = a * (a ^ r * b * (a ^ r)⁻¹) * a⁻¹ * b⁻¹ := by
          simp only [commutatorElement_def, pow_succ']; group
      _ = a * (⁅a ^ r, b⁆ * b) * a⁻¹ * b⁻¹ := by simp [commutatorElement_def]
      _ = ⁅a ^ r, b⁆ * (a * b * a⁻¹ * b⁻¹) := by
          rw [← mul_assoc a ⁅a ^ r, b⁆ b, Subgroup.mem_center_iff.mp (hc (a ^ r)) a]; group
      _ = ⁅a, b⁆ ^ r * ⁅a, b⁆ := by
          rw [commutator_pow_left_of_forall_center hc a r]; rfl
      _ = ⁅a, b⁆ ^ (r + 1) := (pow_succ _ _).symm

private lemma lowerCentralFiltration_pow_mem_mul {G : Type*} [Group G] (K : Subgroup G)
    {m : ℕ} (hm : ∀ g : G, g ^ m ∈ K) :
    ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Group.lowerCentralFiltration G k,
      ∃ w ∈ Group.lowerCentralFiltration K k,
        ∃ z ∈ Group.lowerCentralFiltration G (k + 1), x ^ (m ^ k) = (w : G) * z
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, x, _ => ⟨⟨x ^ m, hm x⟩, by simp, 1, Subgroup.one_mem _, by simp⟩
  | k + 2, _, x, hx => by
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    let N₂ := Group.lowerCentralFiltration G (k + 3)
    let π := QuotientGroup.mk' N₂
    let A : Subgroup (G ⧸ N₂) := (Group.lowerCentralFiltration G (k + 2)).map π
    let S : Subgroup (G ⧸ N₂) :=
      (Group.lowerCentralFiltration K (k + 2)).map (π.comp K.subtype)
    have hA_center : A ≤ Subgroup.center (G ⧸ N₂) := by
      rintro q ⟨g, hg, rfl⟩
      refine Subgroup.mem_center_iff.mpr fun q' ↦ ?_
      obtain ⟨g', rfl⟩ := QuotientGroup.mk'_surjective N₂ q'
      refine (commutatorElement_eq_one_iff_commute.mp ?_).eq
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr <|
        (show ⁅(⊤ : Subgroup G), Group.lowerCentralFiltration G (k + 2)⁆ = N₂ from
          (lowerCentralFiltration_succ_of_pos (by omega : 1 ≤ k + 2)).symm).symm ▸
          Subgroup.commutator_mem_commutator (mem_top g') hg
    let T : Subgroup (G ⧸ N₂) :=
      { carrier := {a : G ⧸ N₂ | a ∈ A ∧ a ^ (m ^ (k + 2)) ∈ S}
        one_mem' := ⟨A.one_mem, by rw [one_pow]; exact S.one_mem⟩
        mul_mem' := fun {a b} ⟨haA, haS⟩ ⟨hbA, hbS⟩ ↦
          ⟨A.mul_mem haA hbA, by
            have hcm : Commute a b := (Subgroup.mem_center_iff.mp (hA_center haA) b).symm
            rw [hcm.mul_pow]; exact S.mul_mem haS hbS⟩
        inv_mem' := fun {a} ⟨haA, haS⟩ ↦
          ⟨A.inv_mem haA, by rw [inv_pow]; exact S.inv_mem haS⟩ }
    have hT_le : Group.lowerCentralFiltration G (k + 2) ≤ T.comap π := by
      rw [lowerCentralFiltration_succ_of_pos hk, Subgroup.commutator_le]
      intro g _ y hy
      have hcomm_center : ∀ u : G ⧸ N₂, ⁅u, π y⁆ ∈ Subgroup.center (G ⧸ N₂) := fun u ↦ by
        obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N₂ u
        refine hA_center ⟨⁅g₀, y⁆, ?_, map_commutatorElement π g₀ y⟩
        rw [lowerCentralFiltration_succ_of_pos hk]
        exact Subgroup.commutator_mem_commutator (mem_top g₀) hy
      obtain ⟨w, hwK, z, hzG, hy_eq⟩ := lowerCentralFiltration_pow_mem_mul K hm (k + 1) hk y hy
      have hz_cent : π z ∈ Subgroup.center (G ⧸ N₂) := hA_center ⟨z, hzG, rfl⟩
      have hcomm_z : ⁅π (g ^ m), π (w : G) * π z⁆ = ⁅π (g ^ m), π (w : G)⁆ := by
        have hcz := Subgroup.mem_center_iff.mp hz_cent
        calc ⁅π (g ^ m), π (w : G) * π z⁆ =
              π (g ^ m) * π (w : G) * (π z * (π (g ^ m))⁻¹) * (π z)⁻¹ * (π (w : G))⁻¹ := by
                simp only [commutatorElement_def]; group
          _ = π (g ^ m) * π (w : G) * ((π (g ^ m))⁻¹ * π z) * (π z)⁻¹ * (π (w : G))⁻¹ := by
                rw [← hcz (π (g ^ m))⁻¹]
          _ = ⁅π (g ^ m), π (w : G)⁆ := by simp only [commutatorElement_def]; group
      refine ⟨⟨⁅g, y⁆, by
        rw [lowerCentralFiltration_succ_of_pos hk]
        exact Subgroup.commutator_mem_commutator (mem_top g) hy, rfl⟩, ?_⟩
      rw [pow_succ, pow_mul, map_commutatorElement,
        ← commutator_pow_right_of_comm_center (hcomm_center (π g)),
        ← map_pow π y (m ^ (k + 1)), hy_eq, map_mul,
        ← commutator_pow_left_of_forall_center (fun u ↦ by
          obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N₂ u
          refine hA_center ⟨⁅g₀, y ^ (m ^ (k + 1))⁆, ?_, by
            rw [map_commutatorElement, hy_eq, map_mul]⟩
          rw [lowerCentralFiltration_succ_of_pos hk]
          exact Subgroup.commutator_mem_commutator (mem_top g₀) (Subgroup.pow_mem _ hy _)),
        ← map_pow π g m, hcomm_z, ← map_commutatorElement]
      dsimp only [S]; rw [Subgroup.mem_map]
      refine ⟨⁅(⟨g ^ m, hm g⟩ : K), w⁆, ?_, by
        rw [MonoidHom.comp_apply, map_commutatorElement]; rfl⟩
      rw [lowerCentralFiltration_succ_of_pos hk]
      exact Subgroup.commutator_mem_commutator (mem_top _) hwK
    have hxT := (hT_le hx).2
    rw [← map_pow] at hxT
    obtain ⟨w, hwK, hwx⟩ := Subgroup.mem_map.mp hxT
    refine ⟨w, hwK, (w : G)⁻¹ * x ^ (m ^ (k + 2)), ?_, by group⟩
    exact (QuotientGroup.eq (s := N₂)).mp (by simpa [π] using hwx)

/-- **Lemma 4.2, isolator intersection** (`arXiv:2304.04438v1`, p. 8): for any nilpotent group `N`
and finite-index subgroup `H ≤_f N`, $H_i = H \cap N_i$. -/
theorem lcsIsolator_subgroup_eq_subgroupOf {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) [H.FiniteIndex] (i : ℕ) :
    lcsIsolator H i = (lcsIsolator N i).subgroupOf H := by
  refine le_antisymm ?_ ?_
  · intro a ha
    obtain ⟨m, hm, hma⟩ := mem_lcsIsolator_iff.mp ha
    exact mem_lcsIsolator_iff.mpr ⟨m, hm,
      map_pow H.subtype a m ▸ map_lowerCentralFiltration_le' H.subtype i
        (Subgroup.mem_map_of_mem H.subtype hma)⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    let K := H.normalCore
    have hK_le : K ≤ H := H.normalCore_le
    have hfin_K : Finite (N ⧸ K) := by
      have : Finite (N ⧸ H) := inferInstance
      rw [show K = (MulAction.toPermHom N (N ⧸ H)).ker from Subgroup.normalCore_eq_ker H]
      exact Finite.of_injective _ (QuotientGroup.kerLift_injective _)
    let m : ℕ := Nat.card (N ⧸ K)
    have hm_pos : 0 < m := Nat.card_pos
    have hm_mem : ∀ x : N, x ^ m ∈ K := fun x ↦ by
      have _ : Fintype (N ⧸ K) := Fintype.ofFinite (N ⧸ K)
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
        show m = Fintype.card (N ⧸ K) from Nat.card_eq_fintype_card, pow_card_eq_one]
    let M : Subgroup N := (Group.lowerCentralFiltration H i).map H.subtype
    let L : Subgroup N := M.isolator
    obtain ⟨c, hc⟩ :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent N)
    have hstep : ∀ d : ℕ, ∀ k : ℕ, i ≤ k → k ≤ c + 1 → (c + 1) - k = d →
        Group.lowerCentralFiltration N k ≤ L := fun d ↦ by
      induction d with
      | zero =>
        intro k _ hk hcd
        obtain rfl : k = c + 1 := by omega
        rw [Group.lowerCentralFiltration_succ, hc]
        exact bot_le
      | succ d ih =>
        intro k hik hk hcd x hx
        have hnext : Group.lowerCentralFiltration N (k + 1) ≤ L :=
          ih (k + 1) (by omega) (by omega) (by omega)
        obtain ⟨w, hwK, z, hz, hpow⟩ :=
          lowerCentralFiltration_pow_mem_mul K hm_mem k (le_trans hi hik) x hx
        have hwM : (w : N) ∈ M := by
          refine ⟨Subgroup.inclusion hK_le w, ?_, rfl⟩
          exact map_lowerCentralFiltration_le' (Subgroup.inclusion hK_le) i
            (Subgroup.mem_map_of_mem _ (Group.antitone_lowerCentralFiltration hik hwK))
        have hpow_mem : x ^ (m ^ k) ∈ L := hpow ▸ L.mul_mem (M.le_isolator hwM) (hnext hz)
        obtain ⟨r, hr, hxr⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hpow_mem
        rw [← pow_mul] at hxr
        exact Subgroup.mem_isolator_iff_exists_pow_mem.mpr
          ⟨m ^ k * r, mul_pos (pow_pos hm_pos k) hr, hxr⟩
    have hNi_le : Group.lowerCentralFiltration N i ≤ L := by
      by_cases hic : i ≤ c + 1
      · exact hstep ((c + 1) - i) i le_rfl hic rfl
      · exact (Group.antitone_lowerCentralFiltration (Nat.le_of_not_ge hic)).trans
          (by rw [Group.lowerCentralFiltration_succ, hc]; exact bot_le)
    intro a ha
    obtain ⟨m₀, hm₀, hma⟩ := mem_lcsIsolator_iff.mp (ha : (a : N) ∈ lcsIsolator N i)
    obtain ⟨r, hr, har⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp (hNi_le hma)
    rw [← pow_mul, ← map_pow H.subtype] at har
    exact mem_lcsIsolator_iff.mpr ⟨m₀ * r, mul_pos hm₀ hr,
      (Subgroup.mem_map_iff_mem H.subtype_injective).mp har⟩

theorem map_lcsIsolator_subtype_le {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) (i : ℕ) :
    (lcsIsolator H i).map H.subtype ≤ H ⊓ lcsIsolator N i := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨m, hm, hma⟩ := mem_lcsIsolator_iff.mp ha
  exact ⟨a.2, mem_lcsIsolator_iff.mpr ⟨m, hm,
    map_pow H.subtype a m ▸ map_lowerCentralFiltration_le' H.subtype i
      (Subgroup.mem_map_of_mem H.subtype hma)⟩⟩

theorem map_lcsIsolator_subtype_eq_inf {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) [H.FiniteIndex] (i : ℕ) :
    (lcsIsolator H i).map H.subtype = H ⊓ lcsIsolator N i := by
  ext x; simp only [Subgroup.mem_map, Subgroup.mem_inf, lcsIsolator_subgroup_eq_subgroupOf H i,
    Subgroup.mem_subgroupOf]
  exact ⟨fun ⟨a, ha, hae⟩ ↦ hae ▸ ⟨a.2, ha⟩, fun ⟨hxH, hxN⟩ ↦ ⟨⟨x, hxH⟩, hxN, rfl⟩⟩

instance instFiniteIndexLcsIsolatorSubgroupOf {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) [H.FiniteIndex] (i : ℕ) :
    (((lcsIsolator H i).map H.subtype).subgroupOf (lcsIsolator N i)).FiniteIndex := by
  have heq : ((lcsIsolator H i).map H.subtype).subgroupOf (lcsIsolator N i) =
      H.subgroupOf (lcsIsolator N i) := by
    ext x; simp only [Subgroup.mem_subgroupOf, map_lcsIsolator_subtype_eq_inf H i, Subgroup.mem_inf,
      and_iff_left x.2]
  rw [heq]; infer_instance

/-- The subgroup $H_i N_{i+1} / N_{i+1} \leq_f N_i / N_{i+1}$ (`arXiv:2304.04438v1`, Section 4.1).
-/
@[expose] def lcsSubfactor {N : Type*} [Group N] [Group.IsNilpotent N] (H : Subgroup N)
    (i : ℕ) : Subgroup (lcsFactor N i) :=
  (((lcsIsolator H i).map H.subtype).subgroupOf (lcsIsolator N i) ⊔
    (lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i)).map
      (QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i)))

theorem lcsSubfactor_eq_map_subgroupOf {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) [H.FiniteIndex] (i : ℕ) :
    lcsSubfactor H i = (H.subgroupOf (lcsIsolator N i)).map
      (QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))) := by
  let π := QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
  have hsub : ((lcsIsolator H i).map H.subtype).subgroupOf (lcsIsolator N i) =
      H.subgroupOf (lcsIsolator N i) := by
    ext x; simp only [Subgroup.mem_subgroupOf, map_lcsIsolator_subtype_eq_inf H i, Subgroup.mem_inf,
      and_iff_left x.2]
  rw [lcsSubfactor, hsub, Subgroup.map_sup,
    show ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i)).map π = ⊥ by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'], sup_bot_eq]

instance instFiniteIndexLcsSubfactor {N : Type*} [Group N] [Group.IsNilpotent N] (H : Subgroup N)
    [H.FiniteIndex] (i : ℕ) : (lcsSubfactor H i).FiniteIndex := by
  rw [lcsSubfactor_eq_map_subgroupOf H i]
  refine ⟨by
    rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)).index_ne_zero⟩

/-- **Lemma 4.2, second isomorphism** (`arXiv:2304.04438v1`, p. 8): natural isomorphism
$H_i / H_{i+1} \cong H_i N_{i+1} / N_{i+1}$. -/
noncomputable def lcsFactorSubgroupMulEquivSubfactor {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) [H.FiniteIndex] (i : ℕ) :
    lcsFactor H i ≃* lcsSubfactor H i := by
  let π := QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
  let ι : ↥(lcsIsolator H i) →* ↥(lcsIsolator N i) :=
    { toFun := fun x ↦ ⟨x.1.1, (map_lcsIsolator_subtype_le H i ⟨x.1, x.2, rfl⟩).2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let f : ↥(lcsIsolator H i) →* lcsSubfactor H i :=
    (π.comp ι).codRestrict (lcsSubfactor H i) fun x ↦
      Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩)
  have hsurj : Function.Surjective f := fun ⟨q, hq⟩ ↦ by
    rw [lcsSubfactor_eq_map_subgroupOf H i] at hq
    obtain ⟨⟨x, hxNi⟩, hxH, rfl⟩ := Subgroup.mem_map.mp hq
    have hxHi : (⟨x, hxH⟩ : H) ∈ lcsIsolator H i :=
      (lcsIsolator_subgroup_eq_subgroupOf H i).symm ▸ hxNi
    exact ⟨⟨⟨x, hxH⟩, hxHi⟩, rfl⟩
  have hker : f.ker = (lcsIsolator H (i + 1)).subgroupOf (lcsIsolator H i) := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, Subgroup.mem_subgroupOf,
      lcsIsolator_subgroup_eq_subgroupOf H (i + 1), Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq_one_iff _
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

end ExampleAndSubgroups

/-! ### 2. Lemma 4.3 (Induced Factor Morphisms $\phi_i$), Prop 4.4, and Remarks 4.5–4.6 -/

section InducedMorphismsAndMatrices

theorem map_mem_lcsIsolator {N : Type*} [Group N] [Group.IsNilpotent N] {H : Subgroup N}
    (φ : H →* N) {i : ℕ} {a : H} (ha : a ∈ lcsIsolator H i) : φ a ∈ lcsIsolator N i := by
  obtain ⟨m, hm, hma⟩ := mem_lcsIsolator_iff.mp ha
  exact mem_lcsIsolator_iff.mpr ⟨m, hm,
    map_pow φ a m ▸ map_lowerCentralFiltration_le' φ i (Subgroup.mem_map_of_mem φ hma)⟩

/-- Every element of $H_i N_{i+1} / N_{i+1}$ is represented by some $a \in H_i$. -/
theorem exists_rep_mem_lcsSubfactor {N : Type*} [Group N] [Group.IsNilpotent N]
    {H : Subgroup N} [H.FiniteIndex] {i : ℕ} (u : lcsSubfactor H i) :
    ∃ a : H, ∃ ha : a ∈ lcsIsolator H i,
      u.1 = QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨a.1, (map_lcsIsolator_subtype_le H i ⟨a, ha, rfl⟩).2⟩ := by
  let x0 : lcsFactor N i := u.1
  have hu : x0 ∈ lcsSubfactor H i := u.2
  rw [lcsSubfactor_eq_map_subgroupOf H i] at hu
  obtain ⟨⟨x, hxNi⟩, hxH, hxu⟩ := Subgroup.mem_map.mp hu
  have hxHi : (⟨x, hxH⟩ : H) ∈ lcsIsolator H i :=
    (lcsIsolator_subgroup_eq_subgroupOf H i).symm ▸ hxNi
  exact ⟨⟨x, hxH⟩, hxHi, hxu.symm⟩

private lemma lcsInducedHom_wd {N : Type*} [Group N] [Group.IsNilpotent N] {H : Subgroup N}
    [H.FiniteIndex] (φ : H →* N) {i : ℕ} {a b : H} (ha : a ∈ lcsIsolator H i)
    (hb : b ∈ lcsIsolator H i)
    (hab : QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨a.1, (map_lcsIsolator_subtype_le H i ⟨a, ha, rfl⟩).2⟩ =
      QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨b.1, (map_lcsIsolator_subtype_le H i ⟨b, hb, rfl⟩).2⟩) :
    QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨φ a, map_mem_lcsIsolator φ ha⟩ =
      QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨φ b, map_mem_lcsIsolator φ hb⟩ := by
  have h1 : a⁻¹ * b ∈ lcsIsolator H (i + 1) := by
    rw [lcsIsolator_subgroup_eq_subgroupOf H (i + 1)]
    exact (QuotientGroup.eq.mp hab : _ ∈ (lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
  have h2 : (φ a)⁻¹ * φ b ∈ lcsIsolator N (i + 1) := by
    rw [← map_inv, ← map_mul]; exact map_mem_lcsIsolator φ h1
  exact QuotientGroup.eq.mpr h2

/-- **Lemma 4.3** (`arXiv:2304.04438v1`, `\label{induced morphism}`, p. 8): the induced factor
morphism $\phi_i : H_i N_{i+1} / N_{i+1} \to N_i / N_{i+1}$. -/
noncomputable def lcsInducedHom {N : Type*} [Group N] [Group.IsNilpotent N] {H : Subgroup N}
    [H.FiniteIndex] (φ : H →* N) (i : ℕ) : lcsSubfactor H i →* lcsFactor N i where
  toFun u :=
    let rep := exists_rep_mem_lcsSubfactor u
    QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
      ⟨φ rep.choose, map_mem_lcsIsolator φ rep.choose_spec.choose⟩
  map_one' := by
    classical
    let rep := exists_rep_mem_lcsSubfactor (1 : lcsSubfactor H i)
    have hwd := lcsInducedHom_wd φ rep.choose_spec.choose (Subgroup.one_mem _)
      rep.choose_spec.choose_spec.symm
    rw [hwd]
    change QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨φ 1, map_mem_lcsIsolator φ (Subgroup.one_mem _)⟩ = 1
    rw [show (⟨φ 1, map_mem_lcsIsolator φ (Subgroup.one_mem _)⟩ : ↥(lcsIsolator N i)) = 1 from
      Subtype.ext (map_one φ), map_one]
  map_mul' u v := by
    classical
    let π := QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
    let ru := exists_rep_mem_lcsSubfactor u
    let rv := exists_rep_mem_lcsSubfactor v
    let ruv := exists_rep_mem_lcsSubfactor (u * v)
    have heq :
        π ⟨ruv.choose.1, (map_lcsIsolator_subtype_le H i ⟨_, ruv.choose_spec.choose, rfl⟩).2⟩ =
        π ⟨(ru.choose * rv.choose).1,
          (map_lcsIsolator_subtype_le H i
            ⟨_, Subgroup.mul_mem _ ru.choose_spec.choose rv.choose_spec.choose, rfl⟩).2⟩ := by
      calc π ⟨ruv.choose.1, _⟩ = (u * v).1 := ruv.choose_spec.choose_spec.symm
        _ = u.1 * v.1 := rfl
        _ = π ⟨ru.choose.1, _⟩ * π ⟨rv.choose.1, _⟩ :=
            congrArg₂ (· * ·) ru.choose_spec.choose_spec rv.choose_spec.choose_spec
        _ = π ⟨(ru.choose * rv.choose).1, _⟩ := by rw [← map_mul π]; rfl
    have hwd := lcsInducedHom_wd φ ruv.choose_spec.choose
      (Subgroup.mul_mem _ ru.choose_spec.choose rv.choose_spec.choose) heq
    rw [hwd]
    change π ⟨φ (ru.choose * rv.choose), _⟩ = π ⟨φ ru.choose, _⟩ * π ⟨φ rv.choose, _⟩
    rw [← map_mul π]
    exact congrArg π (Subtype.ext (map_mul φ _ _))

theorem lcsInducedHom_mk {N : Type*} [Group N] [Group.IsNilpotent N] {H : Subgroup N}
    [H.FiniteIndex] (φ : H →* N) (i : ℕ) (γ : H) (hγ : γ ∈ lcsIsolator H i) :
    lcsInducedHom φ i
      ⟨QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
          ⟨γ.1, (map_lcsIsolator_subtype_le H i ⟨γ, hγ, rfl⟩).2⟩,
        Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩)⟩ =
      QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨φ γ, map_mem_lcsIsolator φ hγ⟩ := by
  let u : lcsSubfactor H i :=
    ⟨QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
        ⟨γ.1, (map_lcsIsolator_subtype_le H i ⟨γ, hγ, rfl⟩).2⟩,
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩)⟩
  let rep := exists_rep_mem_lcsSubfactor u
  exact lcsInducedHom_wd φ rep.choose_spec.choose hγ rep.choose_spec.choose_spec.symm

/-- **Proposition 4.4** (`arXiv:2304.04438v1`, `\label{formule abels}`, p. 8): for `B ∈ ℤ^{k×k}`
with `det B ≠ 0` and `ψ : B ℤ^k →+ ℤ^k` given by a rational matrix `M ∈ ℚ^{k×k}`,
$R(\psi) = [\mathbb{Z}^k : B \mathbb{Z}^k] |\det(I_k - M)|_\infty$. -/
theorem reidemeisterNumber_matrix_range_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hB : B.det ≠ 0) :
    let mulB : (Fin k → ℤ) →+ (Fin k → ℤ) :=
      AddMonoidHom.mk' (fun z ↦ B *ᵥ z) (Matrix.mulVec_add B)
    let L : AddSubgroup (Fin k → ℤ) := mulB.range
    L.index = B.det.natAbs ∧ L.FiniteIndex ∧
      ∀ (ψ : L →+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ),
        (∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) →
        (AddGroup.reidemeisterNumber ψ).toENNReal =
          ((B.det.natAbs : ℕ) : ℝ≥0∞) *
            Group.ennrealAbsInf (Matrix.det (1 - M.map (algebraMap ℚ ℝ))) := by
  intro mulB L
  have hB_inj : Function.Injective mulB := (injective_iff_map_eq_zero mulB).mpr fun z hz ↦ by
    by_contra hz0
    exact hB (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz0, hz⟩)
  let f : (Fin k → ℤ) →+ L := mulB.codRestrict L fun z ↦ ⟨z, rfl⟩
  let e : (Fin k → ℤ) ≃+ L := AddEquiv.ofBijective f
    ⟨fun z₁ z₂ h ↦ hB_inj (congrArg Subtype.val h), fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
  let bL : Module.Basis (Fin k) ℤ L.toIntSubmodule :=
    (Pi.basisFun ℤ (Fin k)).map (AddEquiv.toIntLinearEquiv e)
  have hidx : L.index = B.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin k)) L bL, Module.Basis.det_apply]
    have hm : (Pi.basisFun ℤ (Fin k)).toMatrix
        (fun j ↦ ((bL j : L.toIntSubmodule) : Fin k → ℤ)) = B := by
      ext i j
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have hbj : ((bL j : L.toIntSubmodule) : Fin k → ℤ) = B *ᵥ Pi.single j 1 := by
        rw [Module.Basis.map_apply, Pi.basisFun_apply]; rfl
      rw [hbj]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact congrArg Int.natAbs (congrArg Matrix.det hm)
  have hfi : L.FiniteIndex := ⟨by rw [hidx, Int.natAbs_ne_zero]; exact hB⟩
  refine ⟨hidx, hfi, fun ψ M hM ↦ ?_⟩
  rw [← hidx]
  exact Group.reidemeisterNumber_finIntHom_eq L ψ M hM

/-- **Remark 4.5** (`arXiv:2304.04438v1`, p. 8): if `ψ : B ℤ^k →+ ℤ^k` is given by `x ↦ M x`,
then `M * B` has integral entries. -/
theorem ratMatrix_mul_intMatrix_integral {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (ψ : (AddMonoidHom.mk' (fun z : Fin k → ℤ ↦ B *ᵥ z) (Matrix.mulVec_add B)).range →+
      (Fin k → ℤ))
    (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    ∃ A : Matrix (Fin k) (Fin k) ℤ,
      M * B.map (algebraMap ℤ ℚ) = A.map (algebraMap ℤ ℚ) := by
  let A : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j ↦ ψ ⟨B *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ i
  refine ⟨A, ?_⟩
  ext i j
  have h1 := congrFun (hM ⟨B *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩) i
  have hcol : (fun l ↦ ((B *ᵥ Pi.single j 1) l : ℚ)) =
      (B.map (algebraMap ℤ ℚ)) *ᵥ Pi.single j (1 : ℚ) := by
    ext l; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, Matrix.mulVec_mulVec] at h1
  have h2 : ((M * B.map (algebraMap ℤ ℚ)) *ᵥ Pi.single j (1 : ℚ)) i =
      (M * B.map (algebraMap ℤ ℚ)) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  exact h1.symm

/-- **Remark 4.6** (`arXiv:2304.04438v1`, `\label{def Mi}`, p. 8): existence and uniqueness of
the rational factor matrix $M_i \in \mathbb{Q}^{k_i \times k_i}$ for $\phi_i$ and Abels' factor
formula $R(\phi_i) = [N_i/N_{i+1} : H_i N_{i+1}/N_{i+1}] |\det(I_{k_i} - M_i)|_\infty$. -/
theorem existsUnique_lcsMatrix_and_reidemeisterNumber {N : Type*} [Group N]
    [Group.IsNilpotent N] {H : Subgroup N} [H.FiniteIndex] (φ : H →* N) {i k : ℕ}
    (e : lcsFactor N i ≃* Multiplicative (Fin k → ℤ)) :
    ∃! M : Matrix (Fin k) (Fin k) ℚ,
      (∀ x : lcsSubfactor H i,
        (fun j ↦ ((e (lcsInducedHom φ i x)).toAdd j : ℚ)) =
          M *ᵥ (fun j ↦ ((e x.1).toAdd j : ℚ))) ∧
      (Group.reidemeisterNumber (lcsInducedHom φ i)).toENNReal =
        ((lcsSubfactor H i).index : ℝ≥0∞) *
          Group.ennrealAbsInf (Matrix.det (1 - M.map (algebraMap ℚ ℝ))) := by
  let _ : CommGroup (lcsFactor N i) :=
    { (inferInstance : Group (lcsFactor N i)) with
      mul_comm := fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm]) }
  let eAdd : Additive (lcsFactor N i) ≃+ (Fin k → ℤ) :=
    { toFun := fun x ↦ (e (Additive.toMul x)).toAdd
      invFun := fun v ↦ Additive.ofMul (e.symm (Multiplicative.ofAdd v))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun x y ↦ by change (e (x.toMul * y.toMul)).toAdd = _; rw [map_mul]; rfl }
  let L : AddSubgroup (Additive (lcsFactor N i)) := Subgroup.toAddSubgroup (lcsSubfactor H i)
  have : L.FiniteIndex :=
    ⟨(Subgroup.FiniteIndex.index_ne_zero : (lcsSubfactor H i).index ≠ 0)⟩
  let ψ : L →+ Additive (lcsFactor N i) :=
    { toFun := fun x ↦ Additive.ofMul (lcsInducedHom φ i ⟨x.1.toMul, x.2⟩)
      map_zero' := by
        change Additive.ofMul (lcsInducedHom φ i 1) = Additive.ofMul 1; rw [map_one]
      map_add' := fun x y ↦ (lcsInducedHom φ i).map_mul ⟨x.1.toMul, x.2⟩ ⟨y.1.toMul, y.2⟩ }
  let L' : AddSubgroup (Fin k → ℤ) := L.map eAdd.toAddMonoidHom
  let eL : L ≃+ L' := eAdd.addSubgroupMap L
  have hidx_eq : L'.index = L.index := AddSubgroup.index_map_equiv L eAdd
  have : L'.FiniteIndex := ⟨hidx_eq ▸ L.index_ne_zero⟩
  let ψ' : L' →+ (Fin k → ℤ) := eAdd.toAddMonoidHom.comp (ψ.comp eL.symm.toAddMonoidHom)
  have hcoe : ∀ y : L', eAdd (eL.symm y : Additive (lcsFactor N i)) = (y : Fin k → ℤ) :=
    fun y ↦ by change (eL (eL.symm y) : Fin k → ℤ) = y.1; simp
  obtain ⟨M, hM', hM_uniq⟩ := Group.existsUnique_matrix_of_finIntHom L' ψ'
  have hM : ∀ x : lcsSubfactor H i,
      (fun j ↦ ((e (lcsInducedHom φ i x)).toAdd j : ℚ)) =
        M *ᵥ (fun j ↦ ((e x.1).toAdd j : ℚ)) := fun x ↦ by
    have h1 := hM' (eL ⟨Additive.ofMul x.1, x.2⟩)
    have hL : (eL ⟨Additive.ofMul x.1, x.2⟩ : Fin k → ℤ) = (e x.1).toAdd := rfl
    have hψ' : ψ' (eL ⟨Additive.ofMul x.1, x.2⟩) = (e (lcsInducedHom φ i x)).toAdd := by
      change eAdd (ψ (eL.symm (eL ⟨Additive.ofMul x.1, x.2⟩))) = _
      rw [eL.symm_apply_apply]; rfl
    simpa [hL, hψ'] using h1
  have hR_eq : Group.reidemeisterNumber (lcsInducedHom φ i) = AddGroup.reidemeisterNumber ψ :=
    Group.reidemeisterNumber_congr_multiplicative
      (MulEquiv.refl _) (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hL_idx : L.index = (lcsSubfactor H i).index := rfl
  refine ⟨M, ⟨hM, ?_⟩, fun M' ⟨hM', _⟩ ↦ hM_uniq M' fun y ↦ ?_⟩
  · have hAb := (Group.reidemeisterNumber_addSubgroupHom_eq eAdd L ψ M hM).1
    rwa [← hR_eq, hL_idx] at hAb
  · have hx := hM' ⟨(eL.symm y).1.toMul, (eL.symm y).2⟩
    have hψ'' : ψ' y = (e (lcsInducedHom φ i ⟨(eL.symm y).1.toMul, (eL.symm y).2⟩)).toAdd :=
      rfl
    have hy' : (y : Fin k → ℤ) = (e (eL.symm y).1.toMul).toAdd :=
      (hcoe y).symm
    simpa [hψ'', hy'] using hx

end InducedMorphismsAndMatrices

/-! ### 3. Lemma 4.7 (Gonçalves–Wong Comparison) and Lemma 4.9 (Eigenvalue 1 Criterion) -/

section DiagramAndEigenvalueOne

/-- **Lemma 4.7(1)** (`arXiv:2304.04438v1`, `\label{connection Reidemeister numbers}`, p. 9):
if $R(\bar\varphi) = \infty$, then $R(\varphi) = \infty$. -/
theorem reidemeisterNumber_diagram_eq_top_of_quotient {A₂ B₂ : Type*} [Group A₂] [Group B₂]
    (_ι : A₂ →* B₂) (_hι : Function.Injective _ι) [_ι.range.Normal]
    {A₁ : Subgroup A₂} {B₁ : Subgroup B₂} (_hA₁ : A₁.map _ι = B₁ ⊓ _ι.range)
    (φ : B₁ →* B₂) (hφ : ∀ b : B₁, (b : B₂) ∈ _ι.range → φ b ∈ _ι.range)
    (hquot : Group.reidemeisterNumber (Group.quotientInducedHom φ hφ) = ⊤) :
    Group.reidemeisterNumber φ = ⊤ :=
  Group.reidemeisterNumber_eq_top_of_quotient φ hφ hquot

/-- **Lemma 4.7(2)** (`arXiv:2304.04438v1`, `\label{connection Reidemeister numbers}`, p. 9):
if $|\mathrm{Fix}(\bar\varphi)| < \infty$ and $R(\varphi') = \infty$, then $R(\varphi) = \infty$. -/
theorem reidemeisterNumber_diagram_eq_top_of_ker {B₂ : Type*} [Group B₂] {A₂ : Subgroup B₂}
    [A₂.Normal] {B₁ : Subgroup B₂} (φ : B₁ →* B₂) (hφ : ∀ a : B₁, (a : B₂) ∈ A₂ → φ a ∈ A₂)
    (hfix : Finite {x : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) //
      Group.quotientInducedHom φ hφ x = x})
    (hker : Group.reidemeisterNumber (Group.kerRestrictedHom φ hφ) = ⊤) :
    Group.reidemeisterNumber φ = ⊤ :=
  Group.reidemeisterNumber_eq_top_of_ker_of_finite_fixedPoints φ hφ hfix hker

/-- **Lemma 4.7(3)** (`arXiv:2304.04438v1`, `\label{connection Reidemeister numbers}`, p. 9):
if $A_2 \le Z(B_2)$, then $R(\varphi) \le R(\bar\varphi) R(\varphi')$. -/
theorem reidemeisterNumber_diagram_le {B₂ : Type*} [Group B₂] {A₂ : Subgroup B₂}
    [A₂.Normal] {B₁ : Subgroup B₂} (φ : B₁ →* B₂) (hφ : ∀ a : B₁, (a : B₂) ∈ A₂ → φ a ∈ A₂)
    (hA₂ : A₂ ≤ Subgroup.center B₂) :
    Group.reidemeisterNumber φ ≤
      Group.reidemeisterNumber (Group.quotientInducedHom φ hφ) *
        Group.reidemeisterNumber (Group.kerRestrictedHom φ hφ) := by
  rw [mul_comm]
  exact Group.reidemeisterNumber_le_mul_of_le_center φ hφ hA₂

theorem reidemeisterNumber_shortExact_eq_top_of_quotient {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] {H : Subgroup G} (φ : H →* G) (hφ : ∀ a : H, (a : G) ∈ K → φ a ∈ K)
    (hquot : Group.reidemeisterNumber (Group.quotientInducedHom φ hφ) = ⊤) :
    Group.reidemeisterNumber φ = ⊤ :=
  Group.reidemeisterNumber_eq_top_of_quotient φ hφ hquot

theorem reidemeisterNumber_shortExact_eq_top_of_ker {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] {H : Subgroup G} (φ : H →* G) (hφ : ∀ a : H, (a : G) ∈ K → φ a ∈ K)
    (hfix : Finite {x : ↥((H ⊔ K).map (QuotientGroup.mk' K)) //
      Group.quotientInducedHom φ hφ x = x})
    (hker : Group.reidemeisterNumber (Group.kerRestrictedHom φ hφ) = ⊤) :
    Group.reidemeisterNumber φ = ⊤ :=
  Group.reidemeisterNumber_eq_top_of_ker_of_finite_fixedPoints φ hφ hfix hker

theorem reidemeisterNumber_shortExact_le_mul_of_le_center {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] {H : Subgroup G} (φ : H →* G) (hφ : ∀ a : H, (a : G) ∈ K → φ a ∈ K)
    (hK : K ≤ Subgroup.center G) :
    Group.reidemeisterNumber φ ≤
      Group.reidemeisterNumber (Group.kerRestrictedHom φ hφ) *
        Group.reidemeisterNumber (Group.quotientInducedHom φ hφ) :=
  Group.reidemeisterNumber_le_mul_of_le_center φ hφ hK

/-- A homomorphism `ψ : H →* G` from a subgroup `H ≤ G` has eigenvalue `1` (`arXiv:2304.04438v1`,
Section 4.1, lines 563–571) if it admits a nontrivial fixed point $x \in H \setminus \{1\}$
with $\psi(x) = x$. -/
def HasEigenvalueOne {G : Type*} [Group G] {H : Subgroup G} (ψ : H →* G) : Prop :=
  ∃ x : H, x ≠ 1 ∧ ψ x = x.1

@[simp] theorem hasEigenvalueOne_iff {G : Type*} [Group G] {H : Subgroup G} (ψ : H →* G) :
    HasEigenvalueOne ψ ↔ ∃ x : H, x ≠ 1 ∧ ψ x = x.1 :=
  Iff.rfl

theorem hasEigenvalueOne_lcsInducedHom_iff_reidemeisterNumber_eq_top {N : Type*} [Group N]
    [Group.FG N] [Group.IsNilpotent N] {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    {i : ℕ} (hi : 1 ≤ i) :
    HasEigenvalueOne (lcsInducedHom φ i) ↔
      Group.reidemeisterNumber (lcsInducedHom φ i) = ⊤ := by
  have : NeZero i := ⟨by omega⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_lcsFactor (N := N) hi
  let _ : CommGroup (lcsFactor N i) := lcsFactorCommGroup hi
  let eAdd : Additive (lcsFactor N i) ≃+ (Fin (lcsRank N i) → ℤ) :=
    { toFun := fun x ↦ (e (Additive.toMul x)).toAdd
      invFun := fun v ↦ Additive.ofMul (e.symm (Multiplicative.ofAdd v))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun x y ↦ by change (e (x.toMul * y.toMul)).toAdd = _; rw [map_mul]; rfl }
  let L : AddSubgroup (Additive (lcsFactor N i)) := Subgroup.toAddSubgroup (lcsSubfactor H i)
  have : L.FiniteIndex :=
    ⟨(Subgroup.FiniteIndex.index_ne_zero : (lcsSubfactor H i).index ≠ 0)⟩
  let ψ : L →+ Additive (lcsFactor N i) :=
    { toFun := fun x ↦ Additive.ofMul (lcsInducedHom φ i ⟨x.1.toMul, x.2⟩)
      map_zero' := by
        change Additive.ofMul (lcsInducedHom φ i 1) = Additive.ofMul 1; rw [map_one]
      map_add' := fun x y ↦ (lcsInducedHom φ i).map_mul ⟨x.1.toMul, x.2⟩ ⟨y.1.toMul, y.2⟩ }
  let L' : AddSubgroup (Fin (lcsRank N i) → ℤ) := L.map eAdd.toAddMonoidHom
  let eL : L ≃+ L' := eAdd.addSubgroupMap L
  have : L'.FiniteIndex := ⟨(AddSubgroup.index_map_equiv L eAdd).symm ▸ L.index_ne_zero⟩
  let ψ' : L' →+ (Fin (lcsRank N i) → ℤ) := eAdd.toAddMonoidHom.comp (ψ.comp eL.symm.toAddMonoidHom)
  obtain ⟨M, hM, -⟩ := Group.existsUnique_matrix_of_finIntHom L' ψ'
  have hR_eq : Group.reidemeisterNumber (lcsInducedHom φ i) = AddGroup.reidemeisterNumber ψ' := by
    have h1 := Group.reidemeisterNumber_congr_multiplicative (G := lcsFactor N i)
      (A := Additive (lcsFactor N i)) (H := lcsSubfactor H i) (L := L)
      (φ := lcsInducedHom φ i) (ψ := ψ) (MulEquiv.refl _) (MulEquiv.refl _)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    have h2 := AddGroup.reidemeisterNumber_congr_addEquiv eAdd eL (fun _ ↦ rfl) fun h ↦ by
      change ψ' (eL h) = eAdd (ψ h)
      change eAdd (ψ (eL.symm (eL h))) = eAdd (ψ h)
      rw [eL.symm_apply_apply]
    exact h1.trans h2
  rw [hR_eq, Group.reidemeisterNumber_finIntHom_eq_top_iff L' ψ' M hM,
    Group.det_one_sub_eq_zero_iff_exists_fixedPoint L' ψ' M hM]
  constructor
  · rintro ⟨x, hx_ne, hx_fix⟩
    refine ⟨eL ⟨Additive.ofMul x.1, x.2⟩, fun h0 ↦ hx_ne ?_, ?_⟩
    · have h0' : (⟨Additive.ofMul x.1, x.2⟩ : L) = 0 := eL.injective (by simpa using h0)
      exact Subtype.ext (congrArg Subtype.val h0')
    · change eAdd (ψ (eL.symm (eL ⟨Additive.ofMul x.1, x.2⟩))) = _
      rw [eL.symm_apply_apply]
      change (e (lcsInducedHom φ i x)).toAdd = (e x.1).toAdd
      rw [hx_fix]
  · rintro ⟨y, hy_ne, hy_fix⟩
    let x : lcsSubfactor H i := ⟨(eL.symm y : Additive (lcsFactor N i)).toMul, (eL.symm y).2⟩
    refine ⟨x, fun hx1 ↦ hy_ne ?_, e.injective ?_⟩
    · have hx0 : eL.symm y = 0 := Subtype.ext (congrArg Subtype.val hx1)
      rw [← eL.apply_symm_apply y, hx0, map_zero]
    · apply Multiplicative.toAdd.injective
      change eAdd (ψ (eL.symm y)) = (e x.1).toAdd
      have hcoe_y : eAdd (eL.symm y).1 = (y : Fin (lcsRank N i) → ℤ) :=
        congrArg Subtype.val (eL.apply_symm_apply y)
      rw [show (e x.1).toAdd = eAdd (eL.symm y).1 from rfl, hcoe_y]
      exact hy_fix

/-- **Lemma 4.9** (`arXiv:2304.04438v1`, `\label{eigv 1}`, p. 10):
if $|\mathrm{Fix}(\phi)| = \infty$, then there exists $i \in \{1, \dots, c\}$ such that $\phi_i$
has eigenvalue $1$. -/
theorem exists_hasEigenvalueOne_lcsInducedHom_of_infinite_fixedPoints {N : Type*} [Group N]
    [Group.IsNilpotent N] [IsMulTorsionFree N] {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    {c : ℕ} (hc : Group.nilpotencyClass N ≤ c) (hinf : Infinite {x : H // φ x = x.1}) :
    ∃ i ∈ Finset.Icc 1 c, HasEigenvalueOne (lcsInducedHom φ i) := by
  classical
  obtain ⟨⟨h, hh⟩, hne⟩ := exists_ne (⟨1, map_one φ⟩ : {x : H // φ x = x.1})
  have hh_ne : h ≠ 1 := fun h1 ↦ hne (Subtype.ext h1)
  have hbot : lcsIsolator H (c + 1) = ⊥ := by
    rw [lcsIsolator_subgroup_eq_subgroupOf H (c + 1),
      lcsIsolator_eq_bot_of_nilpotencyClass_le hc, Subgroup.bot_subgroupOf]
  have hnot_top : h ∉ lcsIsolator H (c + 1) := by rwa [hbot, Subgroup.mem_bot]
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    subst hc_eq
    simp only [zero_add, lcsIsolator_one, mem_top, not_true_eq_false] at hnot_top
  let S := (Finset.Icc 1 c).filter (fun k ↦ h ∈ lcsIsolator H k)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hc_pos⟩, by simp⟩
  let k := S.max' ⟨1, h1S⟩
  have hk_mem : k ∈ Finset.Icc 1 c := (Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)).1
  have h_Hk : h ∈ lcsIsolator H k := (Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)).2
  have h_not_next : h ∉ lcsIsolator H (k + 1) := by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk_mem).2 with hkc | hklt
    · rwa [hkc]
    · intro hmem
      exact absurd (S.le_max' (k + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hklt⟩, hmem⟩)) (Nat.not_succ_le_self k)
  let π := QuotientGroup.mk' ((lcsIsolator N (k + 1)).subgroupOf (lcsIsolator N k))
  let x : lcsSubfactor H k :=
    ⟨π ⟨h.1, (map_lcsIsolator_subtype_le H k ⟨h, h_Hk, rfl⟩).2⟩,
      Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ⟨h, h_Hk, rfl⟩)⟩
  refine ⟨k, hk_mem, x, fun hx1 ↦ ?_, ?_⟩
  · have hmem : (⟨h.1, (map_lcsIsolator_subtype_le H k ⟨h, h_Hk, rfl⟩).2⟩ :
        ↥(lcsIsolator N k)) ∈ (lcsIsolator N (k + 1)).subgroupOf (lcsIsolator N k) :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hx1)
    exact h_not_next ((lcsIsolator_subgroup_eq_subgroupOf H (k + 1)).symm ▸
      Subgroup.mem_subgroupOf.mp hmem)
  · rw [lcsInducedHom_mk φ k h h_Hk]
    congr 1; ext; exact hh

end DiagramAndEigenvalueOne

/-! ### 4. Lemmas 4.10 and 4.11 (`N / N_c` Quotient Reductions) -/

section TopQuotientReductions

/-- Top quotient $\overline{N} = N / N_c$ (`arXiv:2304.04438v1`, Section 4.1, line 574). -/
abbrev lcsTopQuotient (N : Type*) [Group N] (c : ℕ) : Type _ :=
  N ⧸ lcsIsolator N c

theorem nilpotencyClass_lcsTopQuotient_le {N : Type*} [Group N] [Group.IsNilpotent N] (k : ℕ) :
    Group.nilpotencyClass (lcsTopQuotient N (k + 1)) ≤ k := by
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
    ← Group.lowerCentralFiltration_succ,
    ← map_lowerCentralFiltration_eq_of_surjective (QuotientGroup.mk' (lcsIsolator N (k + 1)))
      (QuotientGroup.mk'_surjective _),
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact lowerCentralFiltration_le_lcsIsolator (k + 1)

/-- Quotient subgroup $\overline{H} = H N_c / N_c \leq \overline{N}$. -/
@[expose] def lcsQuotientSubgroup {N : Type*} [Group N] [Group.IsNilpotent N] (c : ℕ)
    (H : Subgroup N) : Subgroup (lcsTopQuotient N c) :=
  H.map (QuotientGroup.mk' (lcsIsolator N c))

theorem lcsQuotientSubgroup_eq_sup_map {N : Type*} [Group N] [Group.IsNilpotent N] (c : ℕ)
    (H : Subgroup N) :
    lcsQuotientSubgroup c H =
      (H ⊔ lcsIsolator N c).map (QuotientGroup.mk' (lcsIsolator N c)) := by
  rw [lcsQuotientSubgroup, Subgroup.map_sup,
    show (lcsIsolator N c).map (QuotientGroup.mk' (lcsIsolator N c)) = ⊥ by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'], sup_bot_eq]

instance instFiniteIndexLcsQuotientSubgroup {N : Type*} [Group N] [Group.IsNilpotent N] (c : ℕ)
    (H : Subgroup N) [H.FiniteIndex] : (lcsQuotientSubgroup c H).FiniteIndex :=
  ⟨by
    rw [lcsQuotientSubgroup,
      ← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ H)).index_ne_zero⟩

/-- Induced quotient homomorphism $\overline{\phi} : \overline{H} \to \overline{N}$
(`arXiv:2304.04438v1`, line 596). -/
@[expose] noncomputable def lcsQuotientHom {N : Type*} [Group N] [Group.IsNilpotent N]
    {H : Subgroup N} [H.FiniteIndex] (φ : H →* N) (c : ℕ) :
    lcsQuotientSubgroup c H →* lcsTopQuotient N c :=
  (Group.quotientInducedHom φ (fun _ ha ↦
      map_mem_lcsIsolator φ ((lcsIsolator_subgroup_eq_subgroupOf H c).symm ▸ ha))).comp
    (MulEquiv.subgroupCongr (lcsQuotientSubgroup_eq_sup_map c H)).toMonoidHom

theorem lcsQuotientHom_mk {N : Type*} [Group N] [Group.IsNilpotent N] {H : Subgroup N}
    [H.FiniteIndex] (φ : H →* N) (c : ℕ) (γ : H) :
    lcsQuotientHom φ c ⟨QuotientGroup.mk' (lcsIsolator N c) γ.1,
        Subgroup.mem_map_of_mem _ γ.2⟩ =
      QuotientGroup.mk' (lcsIsolator N c) (φ γ) := by
  let hφc : ∀ a : H, (a : N) ∈ lcsIsolator N c → φ a ∈ lcsIsolator N c :=
    fun a ha ↦ map_mem_lcsIsolator φ ((lcsIsolator_subgroup_eq_subgroupOf H c).symm ▸ ha)
  exact Group.quotientInducedHom_mk φ hφc γ

/-- **Lemma 4.10(1)** (`arXiv:2304.04438v1`, `\label{overline N H}`, p. 10):
$\overline{(N_i)} = (\overline{N})_i$ for $i \le c$. -/
theorem map_lcsIsolator_lcsTopQuotient {N : Type*} [Group N] [Group.IsNilpotent N]
    [IsMulTorsionFree N] {k i : ℕ} (hc : Group.nilpotencyClass N ≤ k) (hi : i ≤ k) :
    (lcsIsolator N i).map (QuotientGroup.mk' (lcsIsolator N k)) =
      lcsIsolator (lcsTopQuotient N k) i := by
  let π := QuotientGroup.mk' (lcsIsolator N k)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hxm⟩ := mem_lcsIsolator_iff.mp hx
    refine mem_lcsIsolator_iff.mpr ⟨m, hm, ?_⟩
    rw [← map_pow, ← map_lowerCentralFiltration_eq_of_surjective π
      (QuotientGroup.mk'_surjective _)]
    exact Subgroup.mem_map_of_mem π hxm
  · intro q hq
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (lcsIsolator N k) q
    obtain ⟨m, hm, hym⟩ := mem_lcsIsolator_iff.mp hq
    rw [← map_pow, ← map_lowerCentralFiltration_eq_of_surjective π
      (QuotientGroup.mk'_surjective _)] at hym
    obtain ⟨α, hα, hyα⟩ := Subgroup.mem_map.mp hym
    have hβ : α⁻¹ * y ^ m ∈ lcsIsolator N k := QuotientGroup.eq.mp hyα
    obtain ⟨l, hl, hβl⟩ := mem_lcsIsolator_iff.mp hβ
    have hcomm : Commute α (α⁻¹ * y ^ m) :=
      Subgroup.mem_center_iff.mp (lcsIsolator_le_center_of_nilpotencyClass_le hc hβ) α
    have hpow : y ^ (m * l) = α ^ l * (α⁻¹ * y ^ m) ^ l := calc
      y ^ (m * l) = (y ^ m) ^ l := pow_mul y m l
      _ = (α * (α⁻¹ * y ^ m)) ^ l := by rw [mul_inv_cancel_left]
      _ = α ^ l * (α⁻¹ * y ^ m) ^ l := hcomm.mul_pow l
    have hyi : y ∈ lcsIsolator N i := mem_lcsIsolator_iff.mpr ⟨m * l, Nat.mul_pos hm hl,
      hpow ▸ (Group.lowerCentralFiltration N i).mul_mem (Subgroup.pow_mem _ hα l)
        (Group.antitone_lowerCentralFiltration hi hβl)⟩
    exact Subgroup.mem_map_of_mem π hyi

/-- **Lemma 4.10(2)** (`arXiv:2304.04438v1`, `\label{overline N H}`, p. 10):
$(\overline{H})_i = \overline{(H_i)}$ for $i \le c$. -/
theorem map_lcsIsolator_lcsQuotientSubgroup {N : Type*} [Group N] [Group.IsNilpotent N]
    [IsMulTorsionFree N] {H : Subgroup N} [H.FiniteIndex] {k i : ℕ}
    (hc : Group.nilpotencyClass N ≤ k) (hi : i ≤ k) :
    (lcsIsolator H i).map ((QuotientGroup.mk' (lcsIsolator N k)).comp H.subtype) =
      (lcsIsolator (lcsQuotientSubgroup k H) i).map (lcsQuotientSubgroup k H).subtype := by
  let π := QuotientGroup.mk' (lcsIsolator N k)
  rw [map_lcsIsolator_subtype_eq_inf (lcsQuotientSubgroup k H) i,
    ← map_lcsIsolator_lcsTopQuotient hc hi, ← Subgroup.map_map, map_lcsIsolator_subtype_eq_inf H i]
  ext q; constructor
  · rintro ⟨x, ⟨hxH, hxNi⟩, rfl⟩
    exact ⟨Subgroup.mem_map_of_mem π hxH, Subgroup.mem_map_of_mem π hxNi⟩
  · rintro ⟨⟨x, hxH, rfl⟩, ⟨y, hyNi, hyx⟩⟩
    have hdiff : y⁻¹ * x ∈ lcsIsolator N k := QuotientGroup.eq.mp hyx
    have hxNi : x ∈ lcsIsolator N i := by
      rw [show x = y * (y⁻¹ * x) by group]
      exact (lcsIsolator N i).mul_mem hyNi (antitone_lcsIsolator hi hdiff)
    exact ⟨x, ⟨hxH, hxNi⟩, rfl⟩

/-- **Lemma 4.11** (`arXiv:2304.04438v1`, `\label{R phi bar}`, p. 10): for $i < c$,
$R((\overline{\phi})_i) = R(\phi_i)$. -/
theorem reidemeisterNumber_lcsInducedHom_lcsQuotientHom {N : Type*} [Group N]
    [Group.IsNilpotent N] [IsMulTorsionFree N] {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    {k i : ℕ} (hc : Group.nilpotencyClass N ≤ k) (hi : i < k) :
    Group.reidemeisterNumber (lcsInducedHom (lcsQuotientHom φ k) i) =
      Group.reidemeisterNumber (lcsInducedHom φ i) := by
  let Q := lcsTopQuotient N k
  let Hbar := lcsQuotientSubgroup k H
  let π := QuotientGroup.mk' (lcsIsolator N k)
  let πN := QuotientGroup.mk' ((lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i))
  let πQ := QuotientGroup.mk' ((lcsIsolator Q (i + 1)).subgroupOf (lcsIsolator Q i))
  have hQ_i : (lcsIsolator N i).map π = lcsIsolator Q i :=
    map_lcsIsolator_lcsTopQuotient hc hi.le
  have hQ_i1 : (lcsIsolator N (i + 1)).map π = lcsIsolator Q (i + 1) :=
    map_lcsIsolator_lcsTopQuotient hc hi
  have hH_i : (lcsIsolator H i).map (π.comp H.subtype) =
      (lcsIsolator Hbar i).map Hbar.subtype :=
    map_lcsIsolator_lcsQuotientSubgroup hc hi.le
  let f : ↥(lcsIsolator N i) →* lcsFactor Q i :=
    { toFun := fun x ↦ πQ ⟨π x.1, hQ_i ▸ Subgroup.mem_map_of_mem π x.2⟩
      map_one' := by
        change πQ ⟨π 1, hQ_i ▸ Subgroup.mem_map_of_mem π (lcsIsolator N i).one_mem⟩ = 1
        rw [show (⟨π 1, hQ_i ▸ Subgroup.mem_map_of_mem π (lcsIsolator N i).one_mem⟩ :
            ↥(lcsIsolator Q i)) = 1 from Subtype.ext (map_one π), map_one]
      map_mul' := fun x y ↦
        (congrArg πQ (Subtype.ext (map_mul π x.1 y.1))).trans (map_mul πQ _ _) }
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have hz' : z ∈ (lcsIsolator N i).map π := hQ_i.symm ▸ hz
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz'
    exact ⟨⟨x, hx⟩, rfl⟩
  have hf_ker : f.ker = (lcsIsolator N (i + 1)).subgroupOf (lcsIsolator N i) := by
    ext x
    have h1 : (πQ ⟨π x.1, hQ_i ▸ Subgroup.mem_map_of_mem π x.2⟩ = 1) ↔
        π x.1 ∈ lcsIsolator Q (i + 1) :=
      (QuotientGroup.eq_one_iff _).trans Subgroup.mem_subgroupOf
    rw [MonoidHom.mem_ker, show f x = πQ ⟨π x.1, hQ_i ▸ Subgroup.mem_map_of_mem π x.2⟩ from rfl,
      h1, Subgroup.mem_subgroupOf, ← hQ_i1, Subgroup.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x.1, hx, rfl⟩⟩
    have hdiff : y⁻¹ * x.1 ∈ lcsIsolator N k := QuotientGroup.eq.mp hyx
    rw [show x.1 = y * (y⁻¹ * x.1) by group]
    exact (lcsIsolator N (i + 1)).mul_mem hy (antitone_lcsIsolator hi hdiff)
  let e : lcsFactor N i ≃* lcsFactor Q i :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have he_mk : ∀ x : ↥(lcsIsolator N i),
      e (πN x) = πQ ⟨π x.1, hQ_i ▸ Subgroup.mem_map_of_mem π x.2⟩ := fun _ ↦ rfl
  have hsub_map : (lcsSubfactor H i).map e.toMonoidHom = lcsSubfactor Hbar i := by
    ext q; simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [lcsSubfactor_eq_map_subgroupOf H i] at hu
      obtain ⟨⟨x, hxNi⟩, hxH, rfl⟩ := Subgroup.mem_map.mp hu
      change e (πN ⟨x, hxNi⟩) ∈ lcsSubfactor Hbar i
      rw [he_mk, lcsSubfactor_eq_map_subgroupOf Hbar i]
      exact Subgroup.mem_map_of_mem πQ (Subgroup.mem_map_of_mem π hxH)
    · intro hq
      rw [lcsSubfactor_eq_map_subgroupOf Hbar i] at hq
      obtain ⟨⟨z, hzQi⟩, hzHbar, rfl⟩ := Subgroup.mem_map.mp hq
      obtain ⟨x, hxH, rfl⟩ := Subgroup.mem_map.mp hzHbar
      have hz' : π x ∈ (lcsIsolator N i).map π := hQ_i.symm ▸ hzQi
      obtain ⟨y, hyNi, hyx⟩ := Subgroup.mem_map.mp hz'
      have hdiff : y⁻¹ * x ∈ lcsIsolator N k := QuotientGroup.eq.mp hyx
      have hxNi : x ∈ lcsIsolator N i := by
        rw [show x = y * (y⁻¹ * x) by group]
        exact (lcsIsolator N i).mul_mem hyNi (antitone_lcsIsolator hi.le hdiff)
      refine ⟨πN ⟨x, hxNi⟩, ?_, rfl⟩
      rw [lcsSubfactor_eq_map_subgroupOf H i]
      exact Subgroup.mem_map_of_mem πN hxH
  let eH : lcsSubfactor H i ≃* lcsSubfactor Hbar i :=
    (Subgroup.equivMapOfInjective (lcsSubfactor H i) e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hsub_map)
  refine (Group.reidemeisterNumber_congr_mulEquiv e eH (fun _ ↦ rfl) fun u ↦ ?_).symm
  obtain ⟨γ, hγ, hu_eq⟩ := exists_rep_mem_lcsSubfactor u
  have hu' : u = ⟨πN ⟨γ.1, (map_lcsIsolator_subtype_le H i ⟨γ, hγ, rfl⟩).2⟩,
      Subgroup.mem_map_of_mem πN (Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩)⟩ := Subtype.ext hu_eq
  let γbar : Hbar := ⟨π γ.1, Subgroup.mem_map_of_mem π γ.2⟩
  have hγbar : γbar ∈ lcsIsolator Hbar i := by
    rw [← Subgroup.mem_map_iff_mem Hbar.subtype_injective, ← hH_i]
    exact ⟨γ, hγ, rfl⟩
  have heHu : eH u = ⟨πQ ⟨γbar.1, (map_lcsIsolator_subtype_le Hbar i ⟨γbar, hγbar, rfl⟩).2⟩,
      Subgroup.mem_map_of_mem πQ (Subgroup.mem_sup_left ⟨γbar, hγbar, rfl⟩)⟩ := by
    apply Subtype.ext; change e u.1 = _
    rw [hu']; exact he_mk ⟨γ.1, (map_lcsIsolator_subtype_le H i ⟨γ, hγ, rfl⟩).2⟩
  rw [heHu, lcsInducedHom_mk (lcsQuotientHom φ k) i γbar hγbar, hu', lcsInducedHom_mk φ i γ hγ,
    he_mk]
  congr 1; ext; exact lcsQuotientHom_mk φ k γ

end TopQuotientReductions

end Papers.arxiv_2304_04438
