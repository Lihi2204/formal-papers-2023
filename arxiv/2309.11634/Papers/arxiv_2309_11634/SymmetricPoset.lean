module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.CoreModelPredicates
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingRelation
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelRecursion
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Support

/-!
# Cohen's Socks Forcing Poset and Symmetric Names

Cohen's $n$-socks forcing poset (`cohenSocksPoset n`), symmetry group (`GPerm n`), actions on
conditions and names (`actCond`, `actName`), hereditarily symmetric names (`IsHS n`), and
block-shift sock-swapping permutations (`swapPerm`) for `arXiv:2309.11634`.

## Source correspondence
- `conway_dividing.tex`: §2 `thm-sock_division` (lines 111–114)
  and §3 Herrlich–Tachtsis remark (lines 268–273).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_11634

private lemma rank_wf : WellFounded (InvImage (· < ·) (ZFSet.rank : ZFSet.{0} → Ordinal.{0})) :=
  InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{0}))

/-! ### 1. $V_{\omega_0}$ and Coordinate Encodings (`ZFSet.{0}`) -/

/-- Canonical embedding of `k : ℕ` as the finite von Neumann ordinal `k ∈ ω`. -/
noncomputable def natZF (k : ℕ) : ZFSet.{0} := (k : Ordinal.{0}).toZFSet
/-- Hereditarily finite sets $V_{\omega_0}$. -/
noncomputable def vOmega : ZFSet.{0} := ZFSet.vonNeumann Ordinal.omega0

theorem natZF_def (k : ℕ) : natZF k = (k : Ordinal.{0}).toZFSet := by rfl
theorem vOmega_def : vOmega = ZFSet.vonNeumann Ordinal.omega0 := by rfl
@[simp] theorem natZF_zero : natZF 0 = ∅ := by simp [natZF, Ordinal.toZFSet_zero]
theorem natZF_succ (k : ℕ) : natZF (k + 1) = insert (natZF k) (natZF k) := by
  simp only [natZF, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
theorem natZF_injective : Function.Injective natZF := fun _ _ h ↦
  Nat.cast_injective (Ordinal.toZFSet_injective h)
@[simp] theorem natZF_inj {a b : ℕ} : natZF a = natZF b ↔ a = b := natZF_injective.eq_iff
theorem natZF_mem_iff {a b : ℕ} : natZF a ∈ natZF b ↔ a < b := by
  rw [natZF, natZF, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]
theorem natZF_mem_omega (k : ℕ) : natZF k ∈ ZFSet.omega.{0} := by
  rw [ZFSet.omega_eq_toZFSet_omega0, natZF, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 k
theorem mem_omega_iff_exists_natZF {x : ZFSet.{0}} :
    x ∈ ZFSet.omega.{0} ↔ ∃ k : ℕ, x = natZF k := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨α, hα, hEq⟩ ↦ ?_, fun ⟨k, hEq⟩ ↦ ⟨k, Ordinal.natCast_lt_omega0 k, hEq.symm⟩⟩
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα; exact ⟨k, hEq.symm⟩
theorem mem_natZF_iff_exists_fin {n : ℕ} {x : ZFSet.{0}} :
    x ∈ natZF n ↔ ∃ k : Fin n, x = natZF k.1 := by
  rw [natZF, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨α, hα, hEq⟩ ↦ ?_, fun ⟨k, hEq⟩ ↦ ⟨k.1, Nat.cast_lt.mpr k.2, hEq.symm⟩⟩
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
  exact ⟨⟨k, Nat.cast_lt.mp hα⟩, hEq.symm⟩
theorem mem_vOmega_iff {x : ZFSet.{0}} : x ∈ vOmega ↔ x.rank < Ordinal.omega0 := by
  rw [vOmega, ZFSet.mem_vonNeumann]
theorem empty_mem_vOmega : (∅ : ZFSet.{0}) ∈ vOmega := by
  rw [mem_vOmega_iff, ZFSet.rank_empty]; exact Ordinal.omega0_pos
theorem natZF_mem_vOmega (k : ℕ) : natZF k ∈ vOmega := by
  rw [mem_vOmega_iff, natZF, Ordinal.rank_toZFSet]; exact Ordinal.natCast_lt_omega0 k

theorem insert_mem_vOmega {a b : ZFSet.{0}} (ha : a ∈ vOmega) (hb : b ∈ vOmega) :
    insert a b ∈ vOmega := by
  obtain ⟨m₁, hm₁⟩ := Ordinal.lt_omega0.mp (mem_vOmega_iff.mp ha)
  obtain ⟨m₂, hm₂⟩ := Ordinal.lt_omega0.mp (mem_vOmega_iff.mp hb)
  refine ZFSet.vonNeumann_subset_of_le (Ordinal.natCast_lt_omega0 (max (m₁ + 1) m₂ + 1)).le ?_
  rw [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]
  intro z hz; rw [ZFSet.mem_vonNeumann]
  rcases ZFSet.mem_insert_iff.mp hz with rfl | hzb
  exacts [hm₁ ▸ Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self m₁) (le_max_left _ _)),
    (ZFSet.rank_lt_of_mem hzb).trans_le (hm₂ ▸ Nat.cast_le.mpr (le_max_right _ _))]
theorem pair_mem_vOmega {a b : ZFSet.{0}} (ha : a ∈ vOmega) (hb : b ∈ vOmega) :
    ZFSet.pair a b ∈ vOmega := by
  rw [ZFSet.pair]; exact insert_mem_vOmega (insert_mem_vOmega ha empty_mem_vOmega)
    (insert_mem_vOmega (insert_mem_vOmega ha (insert_mem_vOmega hb empty_mem_vOmega))
      empty_mem_vOmega)

private lemma isRud_insert_mem {M : ZFClass.{0}} (hrud : M.IsRudimentaryClosed)
    {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) : insert a b ∈ M := by
  have hEq : insert a b = ZFSet.sUnion {{a, a}, b} := ZFSet.ext fun z ↦ by
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_sUnion, ZFSet.mem_singleton]
    constructor
    · rintro (rfl | h)
      exacts [⟨{z, z}, .inl rfl, ZFSet.mem_insert _ _⟩, ⟨b, .inr rfl, h⟩]
    · rintro ⟨w, rfl | rfl, hzw⟩
      exacts [.inl (by simpa using hzw), .inr hzw]
  exact hEq ▸ hrud.sUnion_mem (hrud.upair_mem (hrud.upair_mem ha ha) hb)

private lemma finite_ind {P : ZFSet.{0} → Prop} (h0 : P ∅)
    (hins : ∀ a b, P a → P b → P (insert a b)) {y : ZFSet.{0}}
    (hfin : (y : Set ZFSet.{0}).Finite) (hy : ∀ z ∈ y, P z) : P y := by
  classical
  suffices aux : ∀ (S : Finset ZFSet.{0}) (w : ZFSet.{0}),
      (∀ z, z ∈ w ↔ z ∈ S) → (∀ z ∈ S, P z) → P w from
    aux hfin.toFinset y (fun _ ↦ hfin.mem_toFinset.symm)
      fun z hz ↦ hy z (hfin.mem_toFinset.mp hz)
  intro S; induction S using Finset.induction_on with
  | empty => intro w hw _; suffices w = ∅ from this ▸ h0; ext z; simp [hw z]
  | @insert a S ha ih =>
    intro w hw hS; let w' := w.sep (· ≠ a)
    have hw' : ∀ z, z ∈ w' ↔ z ∈ S := fun z ↦ by
      simp only [w', ZFSet.mem_sep, hw z, Finset.mem_insert]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨.inr h, fun hEq ↦ ha (hEq ▸ h)⟩⟩
    have hwEq : w = insert a w' := ZFSet.ext fun z ↦ by
      simp only [ZFSet.mem_insert_iff, hw z, hw' z, Finset.mem_insert]
    exact hwEq ▸ hins a w' (hS a (Finset.mem_insert_self a S))
      (ih w' hw' fun z hz ↦ hS z (Finset.mem_insert_of_mem hz))

private lemma finite_vonNeumann_nat (m : ℕ) :
    (ZFSet.vonNeumann (m : Ordinal.{0}) : Set ZFSet.{0}).Finite := by
  classical
  induction m with
  | zero => simp [ZFSet.vonNeumann_zero]
  | succ k ih =>
    have := ih.to_subtype
    have hsub {u} (hu : u ∈ ZFSet.vonNeumann ((k + 1 : ℕ) : Ordinal.{0})) :
        u ⊆ ZFSet.vonNeumann (k : Ordinal.{0}) :=
      ZFSet.mem_powerset.mp (by
        simpa [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one] using hu)
    have _ : Finite ↥(ZFSet.vonNeumann ((k + 1 : ℕ) : Ordinal.{0}) : Set ZFSet.{0}) :=
      Finite.of_injective (fun y ↦
        (fun z : ↥(ZFSet.vonNeumann (k : Ordinal.{0}) : Set ZFSet.{0}) ↦ z.1 ∈ y.1))
        fun y₁ y₂ hEq ↦ Subtype.ext <| ZFSet.ext fun z ↦
          ⟨fun hz ↦ by simpa using (congrFun hEq ⟨z, hsub y₁.2 hz⟩).mp hz,
           fun hz ↦ by simpa using (congrFun hEq ⟨z, hsub y₂.2 hz⟩).mpr hz⟩
    exact Set.toFinite _

theorem finite_of_mem_vOmega {x : ZFSet.{0}} (hx : x ∈ vOmega) : (x : Set ZFSet.{0}).Finite := by
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (mem_vOmega_iff.mp hx)
  refine (finite_vonNeumann_nat m).subset fun z hz ↦ ?_
  change z ∈ ZFSet.vonNeumann (m : Ordinal.{0})
  rw [ZFSet.mem_vonNeumann, ← hm]; exact ZFSet.rank_lt_of_mem hz
theorem union_mem_vOmega {a b : ZFSet.{0}} (ha : a ∈ vOmega) (hb : b ∈ vOmega) :
    a ∪ b ∈ vOmega :=
  finite_ind empty_mem_vOmega (fun _ _ ↦ insert_mem_vOmega)
    (((finite_of_mem_vOmega ha).union (finite_of_mem_vOmega hb)).subset fun _ ↦ ZFSet.mem_union.mp)
    fun _ hz ↦ (ZFSet.mem_union.mp hz).elim
      (fun h ↦ mem_vOmega_iff.mpr ((ZFSet.rank_lt_of_mem h).trans (mem_vOmega_iff.mp ha)))
      (fun h ↦ mem_vOmega_iff.mpr ((ZFSet.rank_lt_of_mem h).trans (mem_vOmega_iff.mp hb)))
theorem vOmega_subset_of_isZFModel {M : ZFClass.{0}} (hM : M.IsZFModel) :
    (vOmega : ZFClass.{0}) ⊆ M := by
  have hVN : ∀ m : ℕ, (ZFSet.vonNeumann (m : Ordinal.{0}) : ZFClass.{0}) ⊆ M := fun m ↦ by
    induction m with
    | zero => intro z hz; simp only [Nat.cast_zero, ZFSet.vonNeumann_zero] at hz
              exact (ZFSet.notMem_empty z hz).elim
    | succ k ih =>
      intro y hy
      have hsub : y ⊆ ZFSet.vonNeumann (k : Ordinal.{0}) := ZFSet.mem_powerset.mp <| by
        simpa [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one] using hy
      exact finite_ind hM.isRudimentaryClosed.empty_mem
        (fun _ _ ↦ isRud_insert_mem hM.isRudimentaryClosed)
        ((finite_vonNeumann_nat k).subset fun _ hz ↦ hsub hz) fun z hz ↦ ih (hsub hz)
  intro x hx; obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (mem_vOmega_iff.mp hx)
  exact hVN (m + 1) (ZFSet.mem_vonNeumann.mpr
    (by rw [hm, Nat.cast_add, Nat.cast_one]; exact lt_add_one _))
theorem vOmega_eq_rankSlice {M : ZFClass.{0}} (hM : M.IsZFModel) :
    vOmega = M.rankSlice Ordinal.omega0 := by
  ext x; rw [ZFClass.mem_rankSlice_iff, vOmega]
  exact ⟨fun hx ↦ ⟨hx, vOmega_subset_of_isZFModel hM hx⟩, (·.1)⟩
theorem vOmega_mem_of_isZFModel {M : ZFClass.{0}} (hM : M.IsZFModel) : vOmega ∈ M :=
  vOmega_eq_rankSlice hM ▸
    hM.stRnkSlic_mem (ZFSet.omega_eq_toZFSet_omega0.{0} ▸ hM.isRudimentaryClosed.omega_mem)

/-- Canonical encoding of a 3-coordinate sock index `(i, k, r)`. -/
noncomputable def sockIdx3 {n : ℕ} (i : ℕ) (k : Fin n) (r : ℕ) : ZFSet.{0} :=
  ZFSet.pair (ZFSet.pair (natZF i) (natZF k.1)) (natZF r)
/-- Canonical encoding of a 4-coordinate sock index `(i, k, r, m)`. -/
noncomputable def sockIdx4 {n : ℕ} (i : ℕ) (k : Fin n) (r m : ℕ) : ZFSet.{0} :=
  ZFSet.pair (sockIdx3 i k r) (natZF m)
/-- Ambient `ZFSet` space of 3-coordinate sock indices. -/
noncomputable def idx3Space (n : ℕ) : ZFSet.{0} :=
  (ZFSet.omega.{0}.prod (natZF n)).prod ZFSet.omega.{0}
/-- Ambient `ZFSet` space of 4-coordinate sock indices. -/
noncomputable def idx4Space (n : ℕ) : ZFSet.{0} := (idx3Space n).prod ZFSet.omega.{0}

theorem sockIdx3_def {n : ℕ} (i : ℕ) (k : Fin n) (r : ℕ) :
    sockIdx3 i k r = ZFSet.pair (ZFSet.pair (natZF i) (natZF k.1)) (natZF r) := by rfl
theorem sockIdx4_def {n : ℕ} (i : ℕ) (k : Fin n) (r m : ℕ) :
    sockIdx4 i k r m = ZFSet.pair (sockIdx3 i k r) (natZF m) := by rfl
theorem idx3Space_def (n : ℕ) :
    idx3Space n = (ZFSet.omega.{0}.prod (natZF n)).prod ZFSet.omega.{0} := by rfl
theorem idx4Space_def (n : ℕ) : idx4Space n = (idx3Space n).prod ZFSet.omega.{0} := by rfl
theorem sockIdx3_injective {n : ℕ} {i₁ i₂ : ℕ} {k₁ k₂ : Fin n} {r₁ r₂ : ℕ}
    (h : sockIdx3 i₁ k₁ r₁ = sockIdx3 i₂ k₂ r₂) : i₁ = i₂ ∧ k₁ = k₂ ∧ r₁ = r₂ := by
  obtain ⟨h12, h3⟩ := ZFSet.pair_injective h; obtain ⟨h1, h2⟩ := ZFSet.pair_injective h12
  exact ⟨natZF_injective h1, Fin.ext (natZF_injective h2), natZF_injective h3⟩
theorem sockIdx4_injective {n : ℕ} {i₁ i₂ : ℕ} {k₁ k₂ : Fin n} {r₁ r₂ m₁ m₂ : ℕ}
    (h : sockIdx4 i₁ k₁ r₁ m₁ = sockIdx4 i₂ k₂ r₂ m₂) :
    i₁ = i₂ ∧ k₁ = k₂ ∧ r₁ = r₂ ∧ m₁ = m₂ := by
  obtain ⟨h3, hm⟩ := ZFSet.pair_injective h; obtain ⟨hi, hk, hr⟩ := sockIdx3_injective h3
  exact ⟨hi, hk, hr, natZF_injective hm⟩
theorem sockIdx3_mem_idx3Space {n : ℕ} (i : ℕ) (k : Fin n) (r : ℕ) :
    sockIdx3 i k r ∈ idx3Space n := ZFSet.pair_mem_prod.mpr
  ⟨ZFSet.pair_mem_prod.mpr ⟨natZF_mem_omega i, natZF_mem_iff.mpr k.2⟩, natZF_mem_omega r⟩
theorem mem_idx3Space_iff {n : ℕ} {z : ZFSet.{0}} :
    z ∈ idx3Space n ↔ ∃ (i : ℕ) (k : Fin n) (r : ℕ), z = sockIdx3 i k r := by
  refine ⟨fun hz ↦ ?_, fun ⟨i, k, r, hEq⟩ ↦ hEq ▸ sockIdx3_mem_idx3Space i k r⟩
  obtain ⟨a, ha, r', hr', rfl⟩ := ZFSet.mem_prod.mp hz
  obtain ⟨i', hi', k', hk', rfl⟩ := ZFSet.mem_prod.mp ha
  obtain ⟨i, rfl⟩ := mem_omega_iff_exists_natZF.mp hi'
  obtain ⟨k, rfl⟩ := mem_natZF_iff_exists_fin.mp hk'
  obtain ⟨r, rfl⟩ := mem_omega_iff_exists_natZF.mp hr'; exact ⟨i, k, r, rfl⟩
theorem sockIdx4_mem_idx4Space {n : ℕ} (i : ℕ) (k : Fin n) (r m : ℕ) :
    sockIdx4 i k r m ∈ idx4Space n :=
  ZFSet.pair_mem_prod.mpr ⟨sockIdx3_mem_idx3Space i k r, natZF_mem_omega m⟩
theorem mem_idx4Space_iff {n : ℕ} {z : ZFSet.{0}} :
    z ∈ idx4Space n ↔ ∃ (i : ℕ) (k : Fin n) (r m : ℕ), z = sockIdx4 i k r m := by
  refine ⟨fun hz ↦ ?_, fun ⟨i, k, r, m, hEq⟩ ↦ hEq ▸ sockIdx4_mem_idx4Space i k r m⟩
  obtain ⟨a, ha, m', hm', rfl⟩ := ZFSet.mem_prod.mp hz
  obtain ⟨i, k, r, rfl⟩ := mem_idx3Space_iff.mp ha
  obtain ⟨m, rfl⟩ := mem_omega_iff_exists_natZF.mp hm'; exact ⟨i, k, r, m, rfl⟩
theorem sockIdx3_mem_vOmega {n : ℕ} (i : ℕ) (k : Fin n) (r : ℕ) : sockIdx3 i k r ∈ vOmega :=
  pair_mem_vOmega (pair_mem_vOmega (natZF_mem_vOmega i) (natZF_mem_vOmega k.1))
    (natZF_mem_vOmega r)
theorem sockIdx4_mem_vOmega {n : ℕ} (i : ℕ) (k : Fin n) (r m : ℕ) : sockIdx4 i k r m ∈ vOmega :=
  pair_mem_vOmega (sockIdx3_mem_vOmega i k r) (natZF_mem_vOmega m)
theorem idx3Space_subset_vOmega (n : ℕ) : idx3Space n ⊆ vOmega := fun _ hz ↦ by
  obtain ⟨i, k, r, rfl⟩ := mem_idx3Space_iff.mp hz; exact sockIdx3_mem_vOmega i k r
theorem idx4Space_subset_vOmega (n : ℕ) : idx4Space n ⊆ vOmega := fun _ hz ↦ by
  obtain ⟨i, k, r, m, rfl⟩ := mem_idx4Space_iff.mp hz; exact sockIdx4_mem_vOmega i k r m
theorem idx3Space_mem_of_isZFModel {M : ZFClass.{0}} (hM : M.IsZFModel) (n : ℕ) :
    idx3Space n ∈ M := hM.isRudimentaryClosed.prod_mem (hM.isRudimentaryClosed.prod_mem
  hM.isRudimentaryClosed.omega_mem (vOmega_subset_of_isZFModel hM (natZF_mem_vOmega n)))
  hM.isRudimentaryClosed.omega_mem
theorem idx4Space_mem_of_isZFModel {M : ZFClass.{0}} (hM : M.IsZFModel) (n : ℕ) :
    idx4Space n ∈ M := hM.isRudimentaryClosed.prod_mem (idx3Space_mem_of_isZFModel hM n)
  hM.isRudimentaryClosed.omega_mem
theorem sockIdx3_mem_of_isZFModel {M : ZFClass.{0}} (hM : M.IsZFModel) {n : ℕ}
    (i : ℕ) (k : Fin n) (r : ℕ) : sockIdx3 i k r ∈ M :=
  vOmega_subset_of_isZFModel hM (sockIdx3_mem_vOmega i k r)
theorem sockIdx4_mem_of_isZFModel {M : ZFClass.{0}} (hM : M.IsZFModel) {n : ℕ}
    (i : ℕ) (k : Fin n) (r m : ℕ) : sockIdx4 i k r m ∈ M :=
  vOmega_subset_of_isZFModel hM (sockIdx4_mem_vOmega i k r m)

/-! ### 2. Cohen Socks Forcing Poset (`cohenSocksPoset n`) -/

/-- Cohen's $n$-socks forcing poset of finite partial functions from `idx4Space n` to `2`. -/
noncomputable def cohenSocksPoset (n : ℕ) : ZFSet.{0} :=
  vOmega.sep fun p ↦ p ⊆ (idx4Space n).prod (natZF 2) ∧ ZFSet.IsPartialFunc p
/-- Reverse-inclusion forcing order on `cohenSocksPoset n`. -/
noncomputable def cohenSocksLe (n : ℕ) : ZFSet.{0} :=
  ((cohenSocksPoset n).prod (cohenSocksPoset n)).sep fun pq ↦ ∃ p q, pq = ZFSet.pair p q ∧ q ⊆ p
/-- Greatest (weakest) condition `∅` of Cohen's $n$-socks forcing poset. -/
def cohenSocksOne : ZFSet.{0} := ∅

theorem cohenSocksPoset_def (n : ℕ) : cohenSocksPoset n =
    vOmega.sep fun p ↦ p ⊆ (idx4Space n).prod (natZF 2) ∧ ZFSet.IsPartialFunc p := by rfl
theorem cohenSocksLe_def (n : ℕ) : cohenSocksLe n = ((cohenSocksPoset n).prod
    (cohenSocksPoset n)).sep fun pq ↦ ∃ p q, pq = ZFSet.pair p q ∧ q ⊆ p := by rfl
theorem cohenSocksOne_def : cohenSocksOne = (∅ : ZFSet.{0}) := by rfl
@[simp] theorem mem_cohenSocksPoset_iff {n : ℕ} {p : ZFSet.{0}} : p ∈ cohenSocksPoset n ↔
    p ∈ vOmega ∧ p ⊆ (idx4Space n).prod (natZF 2) ∧ ZFSet.IsPartialFunc p := ZFSet.mem_sep
@[simp] theorem pair_mem_cohenSocksLe_iff {n : ℕ} {p q : ZFSet.{0}} :
    ZFSet.pair p q ∈ cohenSocksLe n ↔ p ∈ cohenSocksPoset n ∧ q ∈ cohenSocksPoset n ∧ q ⊆ p := by
  simp only [cohenSocksLe, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  refine ⟨fun ⟨⟨hp, hq⟩, _, _, hEq, hsub⟩ ↦ ?_, fun ⟨hp, hq, hsub⟩ ↦ ⟨⟨hp, hq⟩, p, q, rfl, hsub⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact ⟨hp, hq, hsub⟩
theorem mem_cohenSocksLe_iff {n : ℕ} {pq : ZFSet.{0}} : pq ∈ cohenSocksLe n ↔
    ∃ p ∈ cohenSocksPoset n, ∃ q ∈ cohenSocksPoset n, pq = ZFSet.pair p q ∧ q ⊆ p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, q, hq, hEq, hsub⟩ ↦
    hEq ▸ pair_mem_cohenSocksLe_iff.mpr ⟨hp, hq, hsub⟩⟩
  obtain ⟨hpq, p, q, rfl, hsub⟩ := ZFSet.mem_sep.mp h
  obtain ⟨hp, hq⟩ := ZFSet.pair_mem_prod.mp hpq; exact ⟨p, hp, q, hq, rfl, hsub⟩
theorem cohenSocksPoset_mem {M : ZFClass.{0}} (hM : M.IsZFModel) (n : ℕ) :
    cohenSocksPoset n ∈ M := by
  let htr := hM.isTransitiveClass; let domSp := (idx4Space n).prod (natZF 2)
  have hdomSp : domSp ∈ M := hM.isRudimentaryClosed.prod_mem
    (idx4Space_mem_of_isZFModel hM n) (vOmega_subset_of_isZFModel hM (natZF_mem_vOmega 2))
  exact ((((ZFClass.isDef_sub htr).relabel ![1, 0]).fix ⟨domSp, hdomSp⟩).and
    (ZFClass.isDef_isPartialFunc htr)).sep_mem htr hM.satisfiesComprehension
    (vOmega_mem_of_isZFModel hM)
theorem cohenSocksLe_mem {M : ZFClass.{0}} (hM : M.IsZFModel) (n : ℕ) : cohenSocksLe n ∈ M := by
  let htr := hM.isTransitiveClass; have hP := cohenSocksPoset_mem hM n
  have hdef : M.StDef 1 (fun xs ↦ ∃ p q : M, (xs 0).1 = ZFSet.pair p.1 q.1 ∧ q.1 ⊆ p.1) :=
    ZFClass.StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]) <| ZFClass.StDef.ex (ZFClass.StDef.ex
      (((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).and
        ((ZFClass.isDef_sub htr).relabel ![0, 1])))
  have hEq : cohenSocksLe n = ((cohenSocksPoset n).prod (cohenSocksPoset n)).sep fun pq ↦
      ∃ p q : M, pq = ZFSet.pair p.1 q.1 ∧ q.1 ⊆ p.1 := by
    ext pq; simp only [cohenSocksLe, ZFSet.mem_sep]
    refine and_congr_right fun hpq ↦ ⟨fun ⟨p, q, hEq, hsub⟩ ↦ ?_,
      fun ⟨p, q, hEq, hsub⟩ ↦ ⟨p.1, q.1, hEq, hsub⟩⟩
    obtain ⟨_, ha, _, hb, hEq'⟩ := ZFSet.mem_prod.mp hpq
    obtain ⟨hpEq, hqEq⟩ := ZFSet.pair_injective (hEq.symm.trans hEq')
    exact ⟨⟨p, hpEq ▸ htr.mem_of_mem hP ha⟩, ⟨q, hqEq ▸ htr.mem_of_mem hP hb⟩, hEq, hsub⟩
  exact hEq ▸ hdef.sep_mem htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hP hP)
theorem cohenSocksOne_mem {M : ZFClass.{0}} (hM : M.IsZFModel) : cohenSocksOne ∈ M :=
  hM.isRudimentaryClosed.empty_mem

/-- `cohenSocksPoset n` with reverse inclusion is a set-theoretic forcing poset. -/
theorem isZFForcingPoset_cohenSocks (n : ℕ) :
    ZFSet.IsZFForcingPoset (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne :=
  ⟨mem_cohenSocksPoset_iff.mpr ⟨empty_mem_vOmega, ZFSet.empty_subset _, ZFSet.isPartialFunc_empty⟩,
   ZFSet.sep_subset, fun _ hp ↦ pair_mem_cohenSocksLe_iff.mpr ⟨hp, hp, fun _ h ↦ h⟩,
   fun _ hp _ _ _ hr hpq hqr ↦ pair_mem_cohenSocksLe_iff.mpr
     ⟨hp, hr, (pair_mem_cohenSocksLe_iff.mp hqr).2.2.trans (pair_mem_cohenSocksLe_iff.mp hpq).2.2⟩,
   fun _ hp ↦ pair_mem_cohenSocksLe_iff.mpr ⟨hp, mem_cohenSocksPoset_iff.mpr
     ⟨empty_mem_vOmega, ZFSet.empty_subset _, ZFSet.isPartialFunc_empty⟩, ZFSet.empty_subset _⟩⟩

theorem union_mem_cohenSocksPoset {n : ℕ} {p q : ZFSet.{0}}
    (hp : p ∈ cohenSocksPoset n) (hq : q ∈ cohenSocksPoset n)
    (hcompat : ∀ u v₁ v₂ : ZFSet.{0}, ZFSet.pair u v₁ ∈ p → ZFSet.pair u v₂ ∈ q → v₁ = v₂) :
    p ∪ q ∈ cohenSocksPoset n ∧
      ZFSet.pair (p ∪ q) p ∈ cohenSocksLe n ∧ ZFSet.pair (p ∪ q) q ∈ cohenSocksLe n := by
  obtain ⟨hpv, hpsub, hpf⟩ := mem_cohenSocksPoset_iff.mp hp
  obtain ⟨hqv, hqsub, hqf⟩ := mem_cohenSocksPoset_iff.mp hq
  have hu : p ∪ q ∈ cohenSocksPoset n := mem_cohenSocksPoset_iff.mpr ⟨union_mem_vOmega hpv hqv,
    fun z hz ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ hpsub h) (fun h ↦ hqsub h),
    fun z hz ↦ (ZFSet.mem_union.mp hz).elim (hpf.1 z) (hqf.1 z), fun a b₁ b₂ h1 h2 ↦ by
      rcases ZFSet.mem_union.mp h1 with h1p | h1q <;> rcases ZFSet.mem_union.mp h2 with h2p | h2q
      exacts [hpf.2 a b₁ b₂ h1p h2p, hcompat a b₁ b₂ h1p h2q,
        (hcompat a b₂ b₁ h2p h1q).symm, hqf.2 a b₁ b₂ h1q h2q]⟩
  exact ⟨hu, pair_mem_cohenSocksLe_iff.mpr ⟨hu, hp, fun _ hz ↦ ZFSet.mem_union.mpr (.inl hz)⟩,
    pair_mem_cohenSocksLe_iff.mpr ⟨hu, hq, fun _ hz ↦ ZFSet.mem_union.mpr (.inr hz)⟩⟩

theorem exists_r_bound_of_mem_cohenSocksPoset {n : ℕ} {p : ZFSet.{0}}
    (hp : p ∈ cohenSocksPoset n) : ∃ R : ℕ, ∀ (i : ℕ) (k : Fin n) (r m : ℕ) (v : ZFSet.{0}),
      ZFSet.pair (sockIdx4 i k r m) v ∈ p → r < R := by
  classical
  have hfin := finite_of_mem_vOmega (mem_cohenSocksPoset_iff.mp hp).1
  let bnd : ZFSet.{0} → ℕ := fun z ↦
    if h : ∃ t : ℕ × Fin n × ℕ × ℕ × ZFSet.{0},
        z = ZFSet.pair (sockIdx4 t.1 t.2.1 t.2.2.1 t.2.2.2.1) t.2.2.2.2 then
      h.choose.2.2.1 + 1 else 0
  refine ⟨hfin.toFinset.sup bnd, fun i k r m v hmem ↦ ?_⟩
  have hle := Finset.le_sup (f := bnd) (hfin.mem_toFinset.mpr hmem)
  have hbnd : bnd (ZFSet.pair (sockIdx4 i k r m) v) = r + 1 := by
    dsimp only [bnd]; split_ifs with h
    · obtain ⟨hidx, _⟩ := ZFSet.pair_injective h.choose_spec
      obtain ⟨_, _, hr, _⟩ := sockIdx4_injective hidx; rw [← hr]
    · exact (h ⟨(i, k, r, m, v), rfl⟩).elim
  omega

theorem insert_mem_cohenSocksPoset {n i : ℕ} {k : Fin n} {r m : ℕ} {v p : ZFSet.{0}}
    (hp : p ∈ cohenSocksPoset n) (hv : v ∈ natZF 2)
    (hfresh : ∀ v' : ZFSet.{0}, ZFSet.pair (sockIdx4 i k r m) v' ∉ p) :
    insert (ZFSet.pair (sockIdx4 i k r m) v) p ∈ cohenSocksPoset n ∧
      ZFSet.pair (insert (ZFSet.pair (sockIdx4 i k r m) v) p) p ∈ cohenSocksLe n := by
  obtain ⟨hpv, hpsub, hpf⟩ := mem_cohenSocksPoset_iff.mp hp
  have hv0 : v ∈ vOmega := by
    obtain ⟨b, rfl⟩ := mem_natZF_iff_exists_fin.mp hv; exact natZF_mem_vOmega b.1
  have hins : insert (ZFSet.pair (sockIdx4 i k r m) v) p ∈ cohenSocksPoset n := by
    refine mem_cohenSocksPoset_iff.mpr
      ⟨insert_mem_vOmega (pair_mem_vOmega (sockIdx4_mem_vOmega i k r m) hv0) hpv, fun z hz ↦ ?_,
       hpf.insert_mem_iff fun h ↦ let ⟨v', hv'⟩ := ZFSet.mem_dom_iff.mp h; hfresh v' hv'⟩
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hzp
    exacts [ZFSet.pair_mem_prod.mpr ⟨sockIdx4_mem_idx4Space i k r m, hv⟩, hpsub hzp]
  exact ⟨hins, pair_mem_cohenSocksLe_iff.mpr ⟨hins, hp, fun _ hz ↦ ZFSet.mem_insert_of_mem _ hz⟩⟩

/-! ### 3. Symmetry Group `GPerm n`, Group Actions, `IsHS`, and `swapPerm` -/

/-- Finitary symmetry group permuting sock indices `Fin n` and Cohen-real indices `ℕ`. -/
@[ext] structure GPerm (n : ℕ) where
  /-- Permutation of the `n` socks in pair `i`. -/
  ρ : ℕ → Equiv.Perm (Fin n)
  ρ_supp : { i : ℕ | ρ i ≠ 1 }.Finite
  /-- Permutation of Cohen-real indices at pair `i`. -/
  σ : ℕ → Equiv.Perm ℕ
  σ_supp_fst : { i : ℕ | σ i ≠ 1 }.Finite
  σ_supp_snd : ∀ i, { r : ℕ | σ i r ≠ r }.Finite

instance (n : ℕ) : Group (GPerm n) where
  one := ⟨fun _ ↦ 1, by simp, fun _ ↦ 1, by simp, fun _ ↦ by simp⟩
  mul g h := ⟨fun i ↦ g.ρ i * h.ρ i, (g.ρ_supp.union h.ρ_supp).subset
      fun i hi ↦ by_cases (fun h1 ↦ .inr fun h2 ↦ hi (by rw [h1, h2, mul_one])) .inl,
    fun i ↦ g.σ i * h.σ i, (g.σ_supp_fst.union h.σ_supp_fst).subset
      fun i hi ↦ by_cases (fun h1 ↦ .inr fun h2 ↦ hi (by rw [h1, h2, mul_one])) .inl,
    fun i ↦ ((g.σ_supp_snd i).union (h.σ_supp_snd i)).subset fun r hr ↦
      by_cases (fun h1 : h.σ i r = r ↦ .inl fun h2 ↦ hr (by simp [h1, h2])) .inr⟩
  inv g := ⟨fun i ↦ (g.ρ i)⁻¹, g.ρ_supp.subset fun i hi ↦ by simpa using hi,
    fun i ↦ (g.σ i)⁻¹, g.σ_supp_fst.subset fun i hi ↦ by simpa using hi,
    fun i ↦ (g.σ_supp_snd i).subset fun r hr hEq ↦ hr (by conv_lhs => rw [← hEq]; simp)⟩
  mul_assoc _ _ _ := by apply GPerm.ext <;> funext i <;> exact mul_assoc _ _ _
  one_mul _ := by apply GPerm.ext <;> funext i <;> exact one_mul _
  mul_one _ := by apply GPerm.ext <;> funext i <;> exact mul_one _
  inv_mul_cancel _ := by apply GPerm.ext <;> funext i <;> exact inv_mul_cancel _

@[simp] theorem gperm_one_ρ {n : ℕ} (i : ℕ) : (1 : GPerm n).ρ i = 1 := by rfl
@[simp] theorem gperm_one_σ {n : ℕ} (i : ℕ) : (1 : GPerm n).σ i = 1 := by rfl
@[simp] theorem gperm_mul_ρ {n : ℕ} (g h : GPerm n) (i : ℕ) : (g * h).ρ i = g.ρ i * h.ρ i := by rfl
@[simp] theorem gperm_mul_σ {n : ℕ} (g h : GPerm n) (i : ℕ) : (g * h).σ i = g.σ i * h.σ i := by rfl
@[simp] theorem gperm_inv_ρ {n : ℕ} (g : GPerm n) (i : ℕ) : g⁻¹.ρ i = (g.ρ i)⁻¹ := by rfl
@[simp] theorem gperm_inv_σ {n : ℕ} (g : GPerm n) (i : ℕ) : g⁻¹.σ i = (g.σ i)⁻¹ := by rfl

private noncomputable def liftAct {α : Type*} (f : α → ZFSet.{0}) (φ : α → α)
    (x : ZFSet.{0}) : ZFSet.{0} :=
  @dite _ (∃ a : α, x = f a) (Classical.propDecidable _) (fun h ↦ f (φ h.choose)) (fun _ ↦ x)
private lemma liftAct_apply {α : Type*} {f : α → ZFSet.{0}} (hf : Function.Injective f)
    (φ : α → α) (a : α) : liftAct f φ (f a) = f (φ a) := by
  dsimp only [liftAct]; split_ifs with h; exacts [by rw [← hf h.choose_spec], (h ⟨a, rfl⟩).elim]
private lemma liftAct_id {α : Type*} (f : α → ZFSet.{0}) {φ : α → α} (x : ZFSet.{0})
    (hφ : ∀ a, φ a = a) : liftAct f φ x = x := by
  dsimp only [liftAct]; split_ifs with h; exacts [by rw [hφ, ← h.choose_spec], rfl]
private lemma liftAct_comp {α : Type*} {f : α → ZFSet.{0}} (hf : Function.Injective f)
    {φ₁ φ₂ ψ : α → α} (x : ZFSet.{0}) (hφ : ∀ a, ψ a = φ₁ (φ₂ a)) :
    liftAct f ψ x = liftAct f φ₁ (liftAct f φ₂ x) := by
  classical
  by_cases hx : ∃ a : α, x = f a
  · obtain ⟨a, rfl⟩ := hx; simp only [liftAct_apply hf, hφ]
  · have hfix (χ : α → α) : liftAct f χ x = x := by dsimp only [liftAct]; split_ifs; rfl
    rw [hfix φ₂, hfix φ₁, hfix ψ]
private lemma enc3_inj {n : ℕ} :
    Function.Injective (fun t : ℕ × Fin n × ℕ ↦ sockIdx3 t.1 t.2.1 t.2.2) :=
  fun _ _ h ↦ let ⟨h1, h2, h3⟩ := sockIdx3_injective h; Prod.ext h1 (Prod.ext h2 h3)
private lemma enc4_inj {n : ℕ} :
    Function.Injective (fun t : ℕ × Fin n × ℕ × ℕ ↦ sockIdx4 t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  fun _ _ h ↦ let ⟨h1, h2, h3, h4⟩ := sockIdx4_injective h
    Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
private lemma pair_inj_prod :
    Function.Injective (fun t : ZFSet.{0} × ZFSet.{0} ↦ ZFSet.pair t.1 t.2) :=
  fun _ _ h ↦ let ⟨h1, h2⟩ := ZFSet.pair_injective h; Prod.ext h1 h2

/-- Action of `GPerm n` on 3-coordinate sock indices. -/
noncomputable def actIdx3 (n : ℕ) (g : GPerm n) (x : ZFSet.{0}) : ZFSet.{0} :=
  liftAct (fun t : ℕ × Fin n × ℕ ↦ sockIdx3 t.1 t.2.1 t.2.2)
    (fun t ↦ (t.1, g.ρ t.1 t.2.1, g.σ t.1 t.2.2)) x
/-- Action of `GPerm n` on 4-coordinate sock indices. -/
noncomputable def actIdx4 (n : ℕ) (g : GPerm n) (x : ZFSet.{0}) : ZFSet.{0} :=
  liftAct (fun t : ℕ × Fin n × ℕ × ℕ ↦ sockIdx4 t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t ↦ (t.1, g.ρ t.1 t.2.1, g.σ t.1 t.2.2.1, t.2.2.2)) x

@[simp] theorem actIdx3_sockIdx3 {n : ℕ} (g : GPerm n) (i : ℕ) (k : Fin n) (r : ℕ) :
    actIdx3 n g (sockIdx3 i k r) = sockIdx3 i (g.ρ i k) (g.σ i r) :=
  liftAct_apply enc3_inj _ (i, k, r)
@[simp] theorem actIdx4_sockIdx4 {n : ℕ} (g : GPerm n) (i : ℕ) (k : Fin n) (r m : ℕ) :
    actIdx4 n g (sockIdx4 i k r m) = sockIdx4 i (g.ρ i k) (g.σ i r) m :=
  liftAct_apply enc4_inj _ (i, k, r, m)
@[simp] theorem actIdx3_one (n : ℕ) (x : ZFSet.{0}) : actIdx3 n 1 x = x := by
  dsimp only [actIdx3]; exact liftAct_id _ x fun _ ↦ rfl
@[simp] theorem actIdx4_one (n : ℕ) (x : ZFSet.{0}) : actIdx4 n 1 x = x := by
  dsimp only [actIdx4]; exact liftAct_id _ x fun _ ↦ rfl
theorem actIdx3_mul (n : ℕ) (g h : GPerm n) (x : ZFSet.{0}) :
    actIdx3 n (g * h) x = actIdx3 n g (actIdx3 n h x) := by
  dsimp only [actIdx3]; exact liftAct_comp enc3_inj x fun _ ↦ rfl
theorem actIdx4_mul (n : ℕ) (g h : GPerm n) (x : ZFSet.{0}) :
    actIdx4 n (g * h) x = actIdx4 n g (actIdx4 n h x) := by
  dsimp only [actIdx4]; exact liftAct_comp enc4_inj x fun _ ↦ rfl
theorem actIdx4_injective (n : ℕ) (g : GPerm n) : Function.Injective (actIdx4 n g) :=
  fun _ _ hxy ↦ by
    simpa only [← actIdx4_mul, inv_mul_cancel, actIdx4_one] using congrArg (actIdx4 n g⁻¹) hxy
theorem actIdx4_mem_idx4Space_iff {n : ℕ} {g : GPerm n} {x : ZFSet.{0}} :
    actIdx4 n g x ∈ idx4Space n ↔ x ∈ idx4Space n := by
  simp only [mem_idx4Space_iff]
  refine ⟨fun ⟨i, k, r, m, hEq⟩ ↦ ?_, fun ⟨i, k, r, m, hEq⟩ ↦
    ⟨i, g.ρ i k, g.σ i r, m, hEq ▸ actIdx4_sockIdx4 g i k r m⟩⟩
  have hinv := congrArg (actIdx4 n g⁻¹) hEq
  rw [← actIdx4_mul, inv_mul_cancel, actIdx4_one, actIdx4_sockIdx4] at hinv
  exact ⟨i, g⁻¹.ρ i k, g⁻¹.σ i r, m, hinv⟩

private noncomputable def actCondPair (n : ℕ) (g : GPerm n) (z : ZFSet.{0}) : ZFSet.{0} :=
  liftAct (fun t : ZFSet.{0} × ZFSet.{0} ↦ ZFSet.pair t.1 t.2)
    (fun t ↦ (actIdx4 n g t.1, t.2)) z
private lemma actCondPair_pair (n : ℕ) (g : GPerm n) (u v : ZFSet.{0}) :
    actCondPair n g (ZFSet.pair u v) = ZFSet.pair (actIdx4 n g u) v :=
  liftAct_apply pair_inj_prod _ (u, v)
private lemma actCondPair_one (n : ℕ) (z : ZFSet.{0}) : actCondPair n 1 z = z := by
  dsimp only [actCondPair]; exact liftAct_id _ z fun t ↦ Prod.ext (actIdx4_one n t.1) rfl
private lemma actCondPair_mul (n : ℕ) (g h : GPerm n) (z : ZFSet.{0}) :
    actCondPair n (g * h) z = actCondPair n g (actCondPair n h z) := by
  dsimp only [actCondPair]
  exact liftAct_comp pair_inj_prod z fun t ↦ Prod.ext (actIdx4_mul n g h t.1) rfl

/-- Action of `GPerm n` on conditions `p : ZFSet.{0}`. -/
noncomputable def actCond (n : ℕ) (g : GPerm n) (p : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.iUnion fun z : p ↦ {actCondPair n g z.1}
private lemma mem_actCond_aux {n : ℕ} {g : GPerm n} {p z : ZFSet.{0}} :
    z ∈ actCond n g p ↔ ∃ w ∈ p, z = actCondPair n g w := by
  rw [actCond, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨w, hw⟩, h⟩ ↦ ⟨w, hw, ZFSet.mem_singleton.mp h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨⟨w, hw⟩, ZFSet.mem_singleton.mpr h⟩⟩
@[simp] theorem pair_mem_actCond_iff {n : ℕ} {g : GPerm n} {p u v : ZFSet.{0}} :
    ZFSet.pair u v ∈ actCond n g p ↔ ∃ u', ZFSet.pair u' v ∈ p ∧ actIdx4 n g u' = u := by
  classical
  rw [mem_actCond_aux]
  refine ⟨fun ⟨w, hw, hEq⟩ ↦ ?_,
    fun ⟨u', hw, hu⟩ ↦ ⟨ZFSet.pair u' v, hw, by rw [actCondPair_pair, hu]⟩⟩
  by_cases hp : ∃ t : ZFSet.{0} × ZFSet.{0}, w = ZFSet.pair t.1 t.2
  · obtain ⟨⟨u', v'⟩, rfl⟩ := hp; rw [actCondPair_pair] at hEq
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; exact ⟨u', h2 ▸ hw, h1.symm⟩
  · dsimp only [actCondPair, liftAct] at hEq; split_ifs at hEq
    exact (hp ⟨(u, v), hEq.symm⟩).elim
@[simp] theorem actCond_one (n : ℕ) (p : ZFSet.{0}) : actCond n 1 p = p := by
  ext z; rw [mem_actCond_aux]; simp [actCondPair_one]
theorem actCond_mul (n : ℕ) (g h : GPerm n) (p : ZFSet.{0}) :
    actCond n (g * h) p = actCond n g (actCond n h p) := by
  ext z; simp only [mem_actCond_aux, actCondPair_mul]
  exact ⟨fun ⟨w, hw, hEq⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, hEq⟩, fun ⟨_, ⟨w, hw, rfl⟩, hEq⟩ ↦ ⟨w, hw, hEq⟩⟩
@[simp] theorem actCond_inv_cancel (n : ℕ) (g : GPerm n) (p : ZFSet.{0}) :
    actCond n g⁻¹ (actCond n g p) = p := by rw [← actCond_mul, inv_mul_cancel, actCond_one]
@[simp] theorem actCond_empty (n : ℕ) (g : GPerm n) : actCond n g ∅ = ∅ := by
  ext z; rw [mem_actCond_aux]; simp
theorem actCond_mono {n : ℕ} {g : GPerm n} {p q : ZFSet.{0}} (hpq : q ⊆ p) :
    actCond n g q ⊆ actCond n g p := fun _ hz ↦ by
  rw [mem_actCond_aux] at hz ⊢; obtain ⟨w, hw, hEq⟩ := hz; exact ⟨w, hpq hw, hEq⟩
theorem actCond_mem_poset {n : ℕ} (g : GPerm n) {p : ZFSet.{0}} (hp : p ∈ cohenSocksPoset n) :
    actCond n g p ∈ cohenSocksPoset n := by
  obtain ⟨hpv, hpsub, hpf⟩ := mem_cohenSocksPoset_iff.mp hp
  have hsub : actCond n g p ⊆ (idx4Space n).prod (natZF 2) := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_actCond_aux.mp hz
    obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hpsub hw)
    rw [actCondPair_pair]; exact ZFSet.pair_mem_prod.mpr ⟨actIdx4_mem_idx4Space_iff.mpr hu, hv⟩
  refine mem_cohenSocksPoset_iff.mpr ⟨finite_ind empty_mem_vOmega (fun _ _ ↦ insert_mem_vOmega)
    (((finite_of_mem_vOmega hpv).image (actCondPair n g)).subset fun z hz ↦ by
      obtain ⟨w, hw, hEq⟩ := mem_actCond_aux.mp hz; exact ⟨w, hw, hEq.symm⟩)
    (fun z hz ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
      obtain ⟨b, rfl⟩ := mem_natZF_iff_exists_fin.mp hv
      exact pair_mem_vOmega (idx4Space_subset_vOmega n hu) (natZF_mem_vOmega b.1)), hsub,
    fun z hz ↦ let ⟨a, _, b, _, hEq⟩ := ZFSet.mem_prod.mp (hsub hz); ⟨a, b, hEq⟩,
    fun u v₁ v₂ h1 h2 ↦ by
      obtain ⟨u₁, hu₁p, hu₁⟩ := pair_mem_actCond_iff.mp h1
      obtain ⟨u₂, hu₂p, hu₂⟩ := pair_mem_actCond_iff.mp h2
      exact hpf.2 u₁ v₁ v₂ hu₁p ((actIdx4_injective n g (hu₁.trans hu₂.symm)) ▸ hu₂p)⟩

/-- Action of `GPerm n` on forcing names by well-founded recursion on `ZFSet.rank`. -/
noncomputable def actName (n : ℕ) (g : GPerm n) : ZFSet.{0} → ZFSet.{0} :=
  WellFounded.fix rank_wf fun τ ih ↦ ZFSet.iUnion fun z : τ ↦
    {@dite _ (∃ t : ZFSet.{0} × ZFSet.{0}, z.1 = ZFSet.pair t.1 t.2 ∧ t.2 ∈ cohenSocksPoset n)
      (Classical.propDecidable _)
      (fun h ↦ ZFSet.pair (ih h.choose.1 (ZFSet.rank_lt_of_pair_mem (h.choose_spec.1 ▸ z.2)))
        (actCond n g h.choose.2))
      (fun _ ↦ z.1)}

@[simp] theorem mem_actName_iff {n : ℕ} {g : GPerm n} {τ z : ZFSet.{0}} : z ∈ actName n g τ ↔
    (∃ σ p : ZFSet.{0}, ZFSet.pair σ p ∈ τ ∧ p ∈ cohenSocksPoset n ∧
      z = ZFSet.pair (actName n g σ) (actCond n g p)) ∨
    (z ∈ τ ∧ ¬ ∃ σ p : ZFSet.{0}, z = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n) := by
  conv_lhs => rw [actName, WellFounded.fix_eq, ZFSet.mem_iUnion]
  refine ⟨fun ⟨⟨w, hw⟩, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [ZFSet.mem_singleton] at hEq; dsimp only at hEq; split_ifs at hEq with hp
    exacts [.inl ⟨_, _, hp.choose_spec.1 ▸ hw, hp.choose_spec.2, hEq⟩,
      .inr ⟨hEq ▸ hw, fun ⟨σ, p, h1, h2⟩ ↦ hp ⟨(σ, p), hEq ▸ h1, h2⟩⟩]
  · rcases h with ⟨σ, p, hmem, hp, rfl⟩ | ⟨hz, hnot⟩
    · refine ⟨⟨ZFSet.pair σ p, hmem⟩, ZFSet.mem_singleton.mpr ?_⟩
      dsimp only; split_ifs with h
      · obtain ⟨h1, h2⟩ := ZFSet.pair_injective h.choose_spec.1
        exact congrArg₂ ZFSet.pair (congrArg (actName n g) h1) (congrArg (actCond n g) h2)
      · exact (h ⟨(σ, p), rfl, hp⟩).elim
    · refine ⟨⟨z, hz⟩, ZFSet.mem_singleton.mpr ?_⟩
      dsimp only; split_ifs with h; exacts [(hnot ⟨_, _, h.choose_spec⟩).elim, rfl]

@[simp] theorem actName_one (n : ℕ) (τ : ZFSet.{0}) : actName n 1 τ = τ := by
  classical
  induction τ using rank_wf.induction with | h τ ih =>
    ext z; rw [mem_actName_iff]; refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
    · rcases h with ⟨σ, p, hmem, _, rfl⟩ | ⟨hz, _⟩
      exacts [by rw [ih σ (ZFSet.rank_lt_of_pair_mem hmem), actCond_one]; exact hmem, hz]
    · by_cases h : ∃ σ p : ZFSet.{0}, z = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n
      · obtain ⟨σ, p, rfl, hp⟩ := h
        exact .inl ⟨σ, p, hz, hp, by rw [ih σ (ZFSet.rank_lt_of_pair_mem hz), actCond_one]⟩
      · exact .inr ⟨hz, h⟩

theorem actName_mul (n : ℕ) (g h : GPerm n) (τ : ZFSet.{0}) :
    actName n (g * h) τ = actName n g (actName n h τ) := by
  induction τ using rank_wf.induction with | h τ ih =>
    ext z; rw [mem_actName_iff, mem_actName_iff]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rcases hz with ⟨σ, p, hmem, hp, rfl⟩ | ⟨hz, hnot⟩
      · exact .inl ⟨_, _, mem_actName_iff.mpr (.inl ⟨σ, p, hmem, hp, rfl⟩),
          actCond_mem_poset h hp, by rw [ih σ (ZFSet.rank_lt_of_pair_mem hmem), actCond_mul]⟩
      · exact .inr ⟨mem_actName_iff.mpr (.inr ⟨hz, hnot⟩), hnot⟩
    · rcases hz with ⟨σ', p', hmem', hp', rfl⟩ | ⟨hz', hnot⟩
      · rcases mem_actName_iff.mp hmem' with ⟨σ, p, hmem, hp, hEq⟩ | ⟨_, hnot⟩
        · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact .inl ⟨σ, p, hmem, hp, by rw [ih σ (ZFSet.rank_lt_of_pair_mem hmem), actCond_mul]⟩
        · exact (hnot ⟨σ', p', rfl, hp'⟩).elim
      · rcases mem_actName_iff.mp hz' with ⟨σ, p, hmem, hp, rfl⟩ | ⟨hmem, _⟩
        exacts [(hnot ⟨_, _, rfl, actCond_mem_poset h hp⟩).elim, .inr ⟨hmem, hnot⟩]

@[simp] theorem actName_inv_cancel (n : ℕ) (g : GPerm n) (τ : ZFSet.{0}) :
    actName n g⁻¹ (actName n g τ) = τ := by rw [← actName_mul, inv_mul_cancel, actName_one]

theorem pair_mem_actName_iff {n : ℕ} {g : GPerm n} {τ σ p : ZFSet.{0}}
    (hp : p ∈ cohenSocksPoset n) :
    ZFSet.pair σ p ∈ actName n g τ ↔ ZFSet.pair (actName n g⁻¹ σ) (actCond n g⁻¹ p) ∈ τ := by
  rw [mem_actName_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, _, hmem, _, hEq⟩ | ⟨_, hnot⟩
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      simpa only [actName_inv_cancel, actCond_inv_cancel] using hmem
    · exact (hnot ⟨σ, p, rfl, hp⟩).elim
  · refine .inl ⟨actName n g⁻¹ σ, actCond n g⁻¹ p, h, actCond_mem_poset g⁻¹ hp, ?_⟩
    rw [← actName_mul, ← actCond_mul, mul_inv_cancel, actName_one, actCond_one]

theorem actName_checkName (n : ℕ) (g : GPerm n) (x : ZFSet.{0}) :
    actName n g (ZFSet.checkName cohenSocksOne x) = ZFSet.checkName cohenSocksOne x := by
  induction x using rank_wf.induction with | h x ih =>
    have h1 : cohenSocksOne ∈ cohenSocksPoset n := (isZFForcingPoset_cohenSocks n).1
    ext z; rw [mem_actName_iff]; constructor
    · rintro (⟨_, _, hmem, _, rfl⟩ | ⟨hmem, hnot⟩) <;>
        obtain ⟨y, hy, hEq⟩ := ZFClass.stM_checkName_iff.mp hmem
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact ZFClass.stM_checkName_iff.mpr ⟨y, hy,
          by rw [ih y (ZFSet.rank_lt_of_mem hy), cohenSocksOne_def, actCond_empty]⟩
      · exact (hnot ⟨ZFSet.checkName cohenSocksOne y, cohenSocksOne, hEq, h1⟩).elim
    · intro hz; obtain ⟨y, hy, rfl⟩ := ZFClass.stM_checkName_iff.mp hz
      exact .inl ⟨ZFSet.checkName cohenSocksOne y, cohenSocksOne, ZFClass.stM_checkName_iff.mpr
        ⟨y, hy, rfl⟩, h1, by rw [ih y (ZFSet.rank_lt_of_mem hy), cohenSocksOne_def, actCond_empty]⟩

theorem actName_upairName (n : ℕ) (g : GPerm n) (σ τ : ZFSet.{0}) :
    actName n g (ZFSet.upairName cohenSocksOne σ τ) =
      ZFSet.upairName cohenSocksOne (actName n g σ) (actName n g τ) := by
  have h1 : cohenSocksOne ∈ cohenSocksPoset n := (isZFForcingPoset_cohenSocks n).1
  ext z; simp only [mem_actName_iff, ZFSet.upairName_def, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases hz with ⟨_, _, hEq | hEq, _, rfl⟩ | ⟨hEq | hEq, hnot⟩ <;>
      try (obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq)
    exacts [.inl (by rw [cohenSocksOne_def, actCond_empty]),
      .inr (by rw [cohenSocksOne_def, actCond_empty]),
      (hnot ⟨σ, cohenSocksOne, hEq, h1⟩).elim, (hnot ⟨τ, cohenSocksOne, hEq, h1⟩).elim]
  · rcases hz with rfl | rfl
    exacts [.inl ⟨σ, cohenSocksOne, .inl rfl, h1, by rw [cohenSocksOne_def, actCond_empty]⟩,
      .inl ⟨τ, cohenSocksOne, .inr rfl, h1, by rw [cohenSocksOne_def, actCond_empty]⟩]

theorem actName_stPairNm (n : ℕ) (g : GPerm n) (σ τ : ZFSet.{0}) :
    actName n g (ZFSet.stPairNm cohenSocksOne σ τ) =
      ZFSet.stPairNm cohenSocksOne (actName n g σ) (actName n g τ) := by
  simp only [ZFSet.pairName_def, actName_upairName]

/-- Pointwise stabilizer subgroup of a finite coordinate set `E : Finset (ℕ × Fin n × ℕ)`. -/
def fixSubgroup (n : ℕ) (E : Finset (ℕ × Fin n × ℕ)) : Subgroup (GPerm n) where
  carrier := { g : GPerm n | ∀ t ∈ E, g.ρ t.1 t.2.1 = t.2.1 ∧ g.σ t.1 t.2.2 = t.2.2 }
  one_mem' _ _ := ⟨rfl, rfl⟩
  mul_mem' hg hh t ht := ⟨by simp [(hh t ht).1, (hg t ht).1], by simp [(hh t ht).2, (hg t ht).2]⟩
  inv_mem' hg t ht :=
    ⟨by conv_lhs => rw [← (hg t ht).1]; simp, by conv_lhs => rw [← (hg t ht).2]; simp⟩

@[simp] theorem mem_fixSubgroup_iff {n : ℕ} {E : Finset (ℕ × Fin n × ℕ)} {g : GPerm n} :
    g ∈ fixSubgroup n E ↔ ∀ t ∈ E, g.ρ t.1 t.2.1 = t.2.1 ∧ g.σ t.1 t.2.2 = t.2.2 := by rfl
theorem fixSubgroup_union (n : ℕ) (E₁ E₂ : Finset (ℕ × Fin n × ℕ)) :
    fixSubgroup n (E₁ ∪ E₂) = fixSubgroup n E₁ ⊓ fixSubgroup n E₂ := by
  ext g; simp only [Subgroup.mem_inf, mem_fixSubgroup_iff, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun t ht ↦ h t (.inl ht), fun t ht ↦ h t (.inr ht)⟩,
    fun ⟨h1, h2⟩ t ht ↦ ht.elim (h1 t) (h2 t)⟩
theorem conj_fixSubgroup {n : ℕ} (g h : GPerm n) (E : Finset (ℕ × Fin n × ℕ)) :
    h ∈ fixSubgroup n (E.image fun t ↦ (t.1, g.ρ t.1 t.2.1, g.σ t.1 t.2.2)) ↔
      g⁻¹ * h * g ∈ fixSubgroup n E := by
  simp only [mem_fixSubgroup_iff, Finset.mem_image, forall_exists_index, and_imp,
    gperm_mul_ρ, gperm_mul_σ, gperm_inv_ρ, gperm_inv_σ, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨fun H t ht ↦ ?_, fun H t' t ht hEq ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := H _ t ht rfl; exact ⟨by simp [h1], by simp [h2]⟩
  · obtain ⟨h1, h2⟩ := H t ht; subst hEq
    exact ⟨by simpa using congrArg (g.ρ t.1) h1, by simpa using congrArg (g.σ t.1) h2⟩

/-- Predicate asserting that `τ` is fixed pointwise by `fixSubgroup n E`. -/
def IsSym (n : ℕ) (E : Finset (ℕ × Fin n × ℕ)) (τ : ZFSet.{0}) : Prop :=
  ∀ g ∈ fixSubgroup n E, actName n g τ = τ
/-- Predicate asserting that `τ` has a finite stabilizing support `E`. -/
def HasFiniteSupport (n : ℕ) (τ : ZFSet.{0}) : Prop :=
  ∃ E : Finset (ℕ × Fin n × ℕ), IsSym n E τ
@[simp] theorem isSym_iff {n : ℕ} {E : Finset (ℕ × Fin n × ℕ)} {τ : ZFSet.{0}} :
    IsSym n E τ ↔ ∀ g ∈ fixSubgroup n E, actName n g τ = τ := by rfl
@[simp] theorem hasFiniteSupport_iff {n : ℕ} {τ : ZFSet.{0}} :
    HasFiniteSupport n τ ↔ ∃ E : Finset (ℕ × Fin n × ℕ), IsSym n E τ := by rfl

/-- Hereditarily symmetric `cohenSocksPoset n`-names (`IsHS n τ`). -/
noncomputable def IsHS (n : ℕ) : ZFSet.{0} → Prop :=
  WellFounded.fix rank_wf fun τ ih ↦
    (∀ z ∈ τ, ∃ σ p : ZFSet.{0}, z = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n ∧
      ∀ hlt : σ.rank < τ.rank, ih σ hlt) ∧ HasFiniteSupport n τ

theorem isHS_iff {n : ℕ} {τ : ZFSet.{0}} : IsHS n τ ↔
    (∀ z ∈ τ, ∃ σ p : ZFSet.{0}, z = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n ∧ IsHS n σ) ∧
    HasFiniteSupport n τ := by
  conv_lhs => rw [IsHS, WellFounded.fix_eq]
  refine and_congr (forall₂_congr fun z hz ↦ exists_congr fun σ ↦ exists_congr fun p ↦
    and_congr_right fun hEq ↦ and_congr_right fun _ ↦ ?_) Iff.rfl
  exact ⟨fun h ↦ h (ZFSet.rank_lt_of_pair_mem (hEq ▸ hz)), fun h _ ↦ h⟩
theorem isHS_checkName (n : ℕ) (x : ZFSet.{0}) : IsHS n (ZFSet.checkName cohenSocksOne x) := by
  induction x using rank_wf.induction with | h x ih =>
    rw [isHS_iff]; refine ⟨fun z hz ↦ ?_, ⟨∅, fun g _ ↦ actName_checkName n g x⟩⟩
    obtain ⟨y, hy, rfl⟩ := ZFClass.stM_checkName_iff.mp hz
    exact ⟨ZFSet.checkName cohenSocksOne y, cohenSocksOne, rfl,
      (isZFForcingPoset_cohenSocks n).1, ih y (ZFSet.rank_lt_of_mem hy)⟩
theorem isHS_upairName {n : ℕ} {σ τ : ZFSet.{0}} (hσ : IsHS n σ) (hτ : IsHS n τ) :
    IsHS n (ZFSet.upairName cohenSocksOne σ τ) := by
  rw [isHS_iff]; obtain ⟨E₁, hE₁⟩ := (isHS_iff.mp hσ).2; obtain ⟨E₂, hE₂⟩ := (isHS_iff.mp hτ).2
  refine ⟨fun z hz ↦ ?_, ⟨E₁ ∪ E₂, fun g hg ↦ ?_⟩⟩
  · rw [ZFSet.upairName_def, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [⟨σ, cohenSocksOne, rfl, (isZFForcingPoset_cohenSocks n).1, hσ⟩,
      ⟨τ, cohenSocksOne, rfl, (isZFForcingPoset_cohenSocks n).1, hτ⟩]
  · rw [fixSubgroup_union, Subgroup.mem_inf] at hg
    rw [actName_upairName, hE₁ g hg.1, hE₂ g hg.2]
theorem isHS_stPairNm {n : ℕ} {σ τ : ZFSet.{0}} (hσ : IsHS n σ) (hτ : IsHS n τ) :
    IsHS n (ZFSet.stPairNm cohenSocksOne σ τ) :=
  isHS_upairName (isHS_upairName hσ hσ) (isHS_upairName hσ hτ)
theorem isHS_actName {n : ℕ} (g : GPerm n) {τ : ZFSet.{0}} (hτ : IsHS n τ) :
    IsHS n (actName n g τ) := by
  induction τ using rank_wf.induction with | h τ ih =>
    rw [isHS_iff] at hτ ⊢; obtain ⟨hmem, E, hE⟩ := hτ
    refine ⟨fun z hz ↦ ?_, ⟨E.image fun t ↦ (t.1, g.ρ t.1 t.2.1, g.σ t.1 t.2.2), fun h hh ↦ ?_⟩⟩
    · rcases mem_actName_iff.mp hz with ⟨σ, p, hσp, hp, rfl⟩ | ⟨hw, hnot⟩
      · obtain ⟨_, _, hEq', _, hσ'⟩ := hmem (ZFSet.pair σ p) hσp
        exact ⟨actName n g σ, actCond n g p, rfl, actCond_mem_poset g hp,
          ih σ (ZFSet.rank_lt_of_pair_mem hσp) ((ZFSet.pair_injective hEq').1 ▸ hσ')⟩
      · obtain ⟨σ', p', hEq', hp', _⟩ := hmem z hw; exact (hnot ⟨σ', p', hEq', hp'⟩).elim
    · have hconj : g⁻¹ * h * g ∈ fixSubgroup n E := (conj_fixSubgroup g h E).mp hh
      have hmul : h * g = g * (g⁻¹ * h * g) := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
      rw [← actName_mul, hmul, actName_mul, hE _ hconj]

private def shiftBlockFun (R r : ℕ) : ℕ :=
  if r < R then r + R else if r < 2 * R then r - R else r
private def shiftBlockPerm (R : ℕ) : Equiv.Perm ℕ where
  toFun := shiftBlockFun R; invFun := shiftBlockFun R
  left_inv r := by dsimp only [shiftBlockFun]; split_ifs <;> omega
  right_inv r := by dsimp only [shiftBlockFun]; split_ifs <;> omega

/-- Permutation in `GPerm n` swapping socks `k₀, k₁` at index `i₀` and swapping `[0, R)` with
`[R, 2 * R)` on the `r`-coordinate at index `i₀`. -/
def swapPerm (n i₀ : ℕ) (k₀ k₁ : Fin n) (R : ℕ) : GPerm n where
  ρ i := if i = i₀ then Equiv.swap k₀ k₁ else 1
  ρ_supp := (Set.finite_singleton i₀).subset fun i hi ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi; exact hi.1
  σ i := if i = i₀ then shiftBlockPerm R else 1
  σ_supp_fst := (Set.finite_singleton i₀).subset fun i hi ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi; exact hi.1
  σ_supp_snd i := by
    by_cases hi : i = i₀
    · subst hi; refine (Finset.finite_toSet (Finset.range (2 * R))).subset fun r hr ↦ ?_
      simp only [Set.mem_ofPred_eq, ↓reduceIte, Finset.mem_coe, Finset.mem_range] at hr ⊢
      by_contra! hle; apply hr
      dsimp only [shiftBlockPerm, Equiv.coe_fn_mk, shiftBlockFun]; split_ifs <;> omega
    · simp [hi]

@[simp] theorem swapPerm_ρ_self {n i₀ : ℕ} {k₀ k₁ : Fin n} {R : ℕ} :
    (swapPerm n i₀ k₀ k₁ R).ρ i₀ = Equiv.swap k₀ k₁ := by simp [swapPerm]
@[simp] theorem swapPerm_ρ_ne {n i₀ i : ℕ} {k₀ k₁ : Fin n} {R : ℕ} (hi : i ≠ i₀) :
    (swapPerm n i₀ k₀ k₁ R).ρ i = 1 := by simp [swapPerm, hi]
@[simp] theorem swapPerm_σ_ne {n i₀ i : ℕ} {k₀ k₁ : Fin n} {R : ℕ} (hi : i ≠ i₀) :
    (swapPerm n i₀ k₀ k₁ R).σ i = 1 := by simp [swapPerm, hi]
theorem swapPerm_σ_apply_lt {n i₀ : ℕ} {k₀ k₁ : Fin n} {R r : ℕ} (hr : r < R) :
    (swapPerm n i₀ k₀ k₁ R).σ i₀ r = r + R := by
  simp only [swapPerm, ↓reduceIte, shiftBlockPerm, Equiv.coe_fn_mk, shiftBlockFun]; split_ifs; omega
theorem swapPerm_σ_apply_ge {n i₀ : ℕ} {k₀ k₁ : Fin n} {R r : ℕ} (hr : 2 * R ≤ r) :
    (swapPerm n i₀ k₀ k₁ R).σ i₀ r = r := by
  simp only [swapPerm, ↓reduceIte, shiftBlockPerm, Equiv.coe_fn_mk, shiftBlockFun]
  split_ifs <;> omega
theorem swapPerm_mem_fixSubgroup {n i₀ : ℕ} {k₀ k₁ : Fin n} {R : ℕ}
    {E : Finset (ℕ × Fin n × ℕ)}
    (hE : ∀ t ∈ E, t.1 ≠ i₀ ∨ (t.2.1 ≠ k₀ ∧ t.2.1 ≠ k₁ ∧ 2 * R ≤ t.2.2)) :
    swapPerm n i₀ k₀ k₁ R ∈ fixSubgroup n E := by
  rw [mem_fixSubgroup_iff]; rintro ⟨i, k, r⟩ ht
  rcases hE (i, k, r) ht with hi | ⟨hk0, hk1, hr⟩
  · simp [hi]
  · by_cases hi : i = i₀
    · subst hi; exact ⟨by simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1], swapPerm_σ_apply_ge hr⟩
    · simp [hi]
theorem swapPerm_mem_fixSubgroup_of_ne {n i₀ : ℕ} {k₀ k₁ : Fin n} {R : ℕ}
    {E : Finset (ℕ × Fin n × ℕ)} (hE : ∀ t ∈ E, t.1 ≠ i₀) :
    swapPerm n i₀ k₀ k₁ R ∈ fixSubgroup n E := swapPerm_mem_fixSubgroup fun t ht ↦ .inl (hE t ht)

theorem compat_union_actCond_swapPerm {n i₀ : ℕ} {k₀ k₁ : Fin n} {R : ℕ} {p : ZFSet.{0}}
    (hp : p ∈ cohenSocksPoset n)
    (hR : ∀ (k : Fin n) (r m : ℕ) (v : ZFSet.{0}), ZFSet.pair (sockIdx4 i₀ k r m) v ∈ p → r < R) :
    let q := actCond n (swapPerm n i₀ k₀ k₁ R) p
    p ∪ q ∈ cohenSocksPoset n ∧
      ZFSet.pair (p ∪ q) p ∈ cohenSocksLe n ∧ ZFSet.pair (p ∪ q) q ∈ cohenSocksLe n := by
  refine union_mem_cohenSocksPoset hp (actCond_mem_poset (swapPerm n i₀ k₀ k₁ R) hp)
    fun u v₁ v₂ h1 h2 ↦ ?_
  obtain ⟨i, k, r, m, rfl⟩ := mem_idx4Space_iff.mp
    (ZFSet.pair_mem_prod.mp ((mem_cohenSocksPoset_iff.mp hp).2.1 h1)).1
  obtain ⟨u', hu'p, hu'⟩ := pair_mem_actCond_iff.mp h2
  obtain ⟨i', k', r', m', rfl⟩ := mem_idx4Space_iff.mp
    (ZFSet.pair_mem_prod.mp ((mem_cohenSocksPoset_iff.mp hp).2.1 hu'p)).1
  rw [actIdx4_sockIdx4] at hu'; obtain ⟨hi, hk, hr, hm⟩ := sockIdx4_injective hu'
  subst hi; subst hm
  by_cases hi0 : i' = i₀
  · subst hi0; have hr2 := hR k' r' m' v₂ hu'p; rw [swapPerm_σ_apply_lt hr2] at hr
    have hr1 := hR k r m' v₁ h1; omega
  · rw [swapPerm_ρ_ne hi0, Equiv.Perm.one_apply] at hk
    rw [swapPerm_σ_ne hi0, Equiv.Perm.one_apply] at hr; subst hk; subst hr
    exact (mem_cohenSocksPoset_iff.mp hp).2.2.2 _ _ _ h1 hu'p

end Papers.arxiv_2309_11634
