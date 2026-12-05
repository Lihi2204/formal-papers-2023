module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palagorn Phansamdaeng and Pimpen Vejjajiva,
   "The finite sequences and the partitions whose members are finite of a set",
   arXiv:2312.01333 (v1), https://arxiv.org/abs/2312.01333v1. Original paper copyright (c) 2023
   Palagorn Phansamdaeng and Pimpen Vejjajiva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2312_01333.OrdinalPartFin

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Finite Sequences Versus Finite-Block Partitions on Dedekind-Infinite Sets

Choice-free Zermelo–Fraenkel comparison $|\mathrm{seq}(A)| < |\mathrm{Part}_{\mathrm{fin}}(A)|$
for every Dedekind-infinite set $A$ on `ZFSet.{u}` (under standard Lean axioms) for
Palagorn Phansamdaeng and Pimpen Vejjajiva, *"The finite sequences and the partitions whose
members are finite of a set"* (`arXiv:2312.01333v1`), Section 2, Theorem 2.6.

## Main declarations
* `Papers.arxiv_2312_01333.disjointOmegaCopy`, `disjointOmegaCopy_notMem_omega`,
  `cardEq_disjointOmegaCopy`, `cardEq_union_omega_of_isDedekindInfinite`,
  `cardEq_disjointOmegaCopy_union_omega`.
* `Papers.arxiv_2312_01333.singletons_mem_partFinSet`, `seqToPartFin`,
  `seqToPartFin_mem_partFinSet`, `seqToPartFin_injOn`,
  `cardLE_seq_partFinSet_union_omega_of_disjoint`, `cardLE_seq_partFinSet_of_isDedekindInfinite`.
* `Papers.arxiv_2312_01333.cardLT_seq_partFinSet_union_omega_of_disjoint`,
  `cardLT_seq_partFinSet_of_isDedekindInfinite`, `cardLT_seq_partFinSet_omega`.

## Source correspondence
* `main.tex`, Theorem 2.6 (lines 157–189):
  - Disjointness $A \cap \omega = \emptyset$ and $|A| = |A \cup \omega|$ (line 161):
    `disjointOmegaCopy`, `disjointOmegaCopy_notMem_omega`, `cardEq_disjointOmegaCopy`,
    `cardEq_union_omega_of_isDedekindInfinite`, `cardEq_disjointOmegaCopy_union_omega`.
  - Injection $f \colon \mathrm{seq}(A) \to \mathrm{Part}_{\mathrm{fin}}(A \cup \omega)$
    (lines 162–169): `seqToPartFin`, `seqToPartFin_mem_partFinSet`, `seqToPartFin_injOn`,
    `cardLE_seq_partFinSet_union_omega_of_disjoint`,
    `cardLE_seq_partFinSet_of_isDedekindInfinite`.
  - Strict inequality via $\Pi_0 \notin \mathrm{ran}(f)$, transfinite $<_S$, Lemma 2.5
    (`\ref{COR}`), and Hartogs' theorem (lines 171–188):
    `cardLT_seq_partFinSet_union_omega_of_disjoint`,
    `cardLT_seq_partFinSet_of_isDedekindInfinite`, `cardLT_seq_partFinSet_omega`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2312_01333

universe u

open ZFSet

/-! ### 1. Disjoint Copy and Absorption of `omega` on Dedekind-Infinite Sets -/

private def zfEval (Y f x : ZFSet.{u}) : ZFSet.{u} := sUnion (Y.sep fun y ↦ pair x y ∈ f)

private lemma zfEval_eq_of_pair_mem {X Y f x y : ZFSet.{u}}
    (hf : IsFunc X Y f) (hx : x ∈ X) (hxy : pair x y ∈ f) : zfEval Y f x = y := by
  have hsep : Y.sep (fun w ↦ pair x w ∈ f) = {y} := ext fun w ↦ by
    rw [mem_sep, mem_singleton]
    exact ⟨fun ⟨_, hxw⟩ ↦ (hf.2 x hx).unique hxw hxy,
      fun hEq ↦ hEq ▸ ⟨(pair_mem_prod.mp (hf.1 hxy)).2, hxy⟩⟩
  rw [zfEval, hsep, sUnion_singleton]

private lemma pair_zfEval_mem {X Y f x : ZFSet.{u}} (hf : IsFunc X Y f) (hx : x ∈ X) :
    pair x (zfEval Y f x) ∈ f :=
  let ⟨_, hxy, _⟩ := hf.2 x hx; zfEval_eq_of_pair_mem hf hx hxy ▸ hxy

private lemma zfEval_mem {X Y f x : ZFSet.{u}} (hf : IsFunc X Y f) (hx : x ∈ X) :
    zfEval Y f x ∈ Y := (pair_mem_prod.mp (hf.1 (pair_zfEval_mem hf hx))).2

private lemma zfEval_inj_of_isZFInjection {X Y f x₁ x₂ : ZFSet.{u}}
    (hf : IsZFInjection X Y f) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hEq : zfEval Y f x₁ = zfEval Y f x₂) : x₁ = x₂ :=
  let ⟨hfunc, hinj⟩ := isZFInjection_iff.mp hf
  hinj x₁ hx₁ x₂ hx₂ (zfEval Y f x₁) (pair_zfEval_mem hfunc hx₁) (hEq ▸ pair_zfEval_mem hfunc hx₂)

/-- Copy `prod {omega} A = {pair omega x | x ∈ A}` of `A` disjoint from `omega`. -/
def disjointOmegaCopy (A : ZFSet.{u}) : ZFSet.{u} := prod {omega} A

theorem disjointOmegaCopy_def (A : ZFSet.{u}) : disjointOmegaCopy A = prod {omega} A := by rfl

@[simp] theorem mem_disjointOmegaCopy_iff {A p : ZFSet.{u}} :
    p ∈ disjointOmegaCopy A ↔ ∃ x ∈ A, p = pair omega x := by
  rw [disjointOmegaCopy_def, mem_prod]
  exact ⟨fun ⟨u, hu, x, hx, hEq⟩ ↦ ⟨x, hx, hEq.trans (congrArg (pair · x) (mem_singleton.mp hu))⟩,
    fun ⟨x, hx, hEq⟩ ↦ ⟨omega, mem_singleton.mpr rfl, x, hx, hEq⟩⟩

/-- Every element of `disjointOmegaCopy A` lies outside `omega`. -/
theorem disjointOmegaCopy_notMem_omega {A p : ZFSet.{u}} (hp : p ∈ disjointOmegaCopy A) :
    p ∉ (omega : ZFSet.{u}) := by
  obtain ⟨x, _, rfl⟩ := mem_disjointOmegaCopy_iff.mp hp
  intro hmem
  obtain ⟨n, hn⟩ := mem_omega_iff.mp hmem
  obtain ⟨k, _, hk⟩ := mem_zfOfNat_iff.mp
    (hn ▸ mem_insert _ _ : ({(omega : ZFSet.{u})} : ZFSet.{u}) ∈ zfOfNat.{u} n)
  obtain ⟨m, _, hm⟩ := mem_zfOfNat_iff.mp
    (hk ▸ mem_singleton.mpr rfl : (omega : ZFSet.{u}) ∈ zfOfNat.{u} k)
  exact not_isFiniteSet_omega (hm ▸ isFiniteSet_zfOfNat m)

/-- Every set `A` is explicitly equinumerous to `disjointOmegaCopy A`. -/
theorem cardEq_disjointOmegaCopy (A : ZFSet.{u}) : CardEq A (disjointOmegaCopy A) := by
  have hsep : ∀ {x : ZFSet.{u}}, x ∈ A →
      (A.sep fun y ↦ pair (omega : ZFSet.{u}) x = pair omega y) = {x} := fun hx ↦ ext fun y ↦ by
    rw [mem_sep, mem_singleton]
    exact ⟨fun ⟨_, hEq⟩ ↦ (pair_injective hEq).2.symm, fun hEq ↦ hEq.symm ▸ ⟨hx, rfl⟩⟩
  refine cardEq_of_invOn (pair omega) (fun p ↦ sUnion (A.sep fun x ↦ p = pair omega x))
    (fun x hx ↦ mem_disjointOmegaCopy_iff.mpr ⟨x, hx, rfl⟩)
    (fun p hp ↦ let ⟨x, hx, heq⟩ := mem_disjointOmegaCopy_iff.mp hp
      by rw [heq, hsep hx, sUnion_singleton]; exact hx)
    (fun x hx ↦ by rw [hsep hx, sUnion_singleton])
    (fun p hp ↦ let ⟨x, hx, heq⟩ := mem_disjointOmegaCopy_iff.mp hp
      by rw [heq, hsep hx, sUnion_singleton])

/-- Every Dedekind-infinite set `A` satisfies `CardEq A (A ∪ omega)` in $\mathrm{ZF}$. -/
theorem cardEq_union_omega_of_isDedekindInfinite {A : ZFSet.{u}}
    (hA : IsDedekindInfinite A) : CardEq A (A ∪ omega) := by
  classical
  obtain ⟨e, he⟩ := cardLE_iff.mp (isDedekindInfinite_iff.mp hA)
  have he_f := (isZFInjection_iff.mp he).1
  let d : ℕ → ZFSet.{u} := fun k ↦ zfEval A e (zfOfNat.{u} k)
  have hd_mem : ∀ k, d k ∈ A := fun k ↦ zfEval_mem he_f (zfOfNat_mem_omega k)
  have hd_inj : Function.Injective d := fun k₁ k₂ hEq ↦ zfOfNat_inj.mp
    (zfEval_inj_of_isZFInjection he (zfOfNat_mem_omega k₁) (zfOfNat_mem_omega k₂) hEq)
  let W : ZFSet.{u} := omega \ A
  have hW_ex : ∀ {z : ZFSet.{u}}, z ∈ W → ∃ k : ℕ, zfOfNat.{u} k = z :=
    fun hzW ↦ mem_omega_iff.mp (mem_sdiff.mp hzW).1
  let M : ZFSet.{u} := (A ∪ omega).sep fun z ↦ z ∈ W ∨ ∃ k : ℕ, d k = z
  let idx : (z : ZFSet.{u}) → z ∈ M → ℕ := fun z hzM ↦
    if hzW : z ∈ W then 2 * Classical.choose (hW_ex hzW) + 1
    else 2 * Classical.choose ((mem_sep.mp hzM).2.resolve_left hzW)
  have hidx_inj : ∀ {z₁ z₂ : ZFSet.{u}} (h₁ : z₁ ∈ M) (h₂ : z₂ ∈ M),
      idx z₁ h₁ = idx z₂ h₂ → z₁ = z₂ := fun {z₁ z₂} h₁ h₂ hEq ↦ by
    dsimp only [idx] at hEq
    split_ifs at hEq with hW₁ hW₂ hW₂ <;> try omega
    · have hk : Classical.choose (hW_ex hW₁) = Classical.choose (hW_ex hW₂) := by omega
      rw [← Classical.choose_spec (hW_ex hW₁), hk, Classical.choose_spec (hW_ex hW₂)]
    · have c₁ := Classical.choose_spec ((mem_sep.mp h₁).2.resolve_left hW₁)
      have c₂ := Classical.choose_spec ((mem_sep.mp h₂).2.resolve_left hW₂)
      have hk : Classical.choose ((mem_sep.mp h₁).2.resolve_left hW₁) =
          Classical.choose ((mem_sep.mp h₂).2.resolve_left hW₂) := by omega
      rw [← c₁, hk, c₂]
  let bwd : ZFSet.{u} → ZFSet.{u} := fun z ↦ if hzM : z ∈ M then d (idx z hzM) else z
  have hbwd_mem : ∀ z ∈ A ∪ omega, bwd z ∈ A := fun z hz ↦ by
    dsimp only [bwd]; split_ifs with hzM
    · exact hd_mem _
    · exact (mem_union.mp hz).elim id fun hzO ↦
        by_contra fun hnA ↦ hzM (mem_sep.mpr ⟨hz, Or.inl (mem_sdiff.mpr ⟨hzO, hnA⟩)⟩)
  have hbwd_M_iff : ∀ {z : ZFSet.{u}}, z ∈ A ∪ omega → ((∃ m, d m = bwd z) ↔ z ∈ M) :=
    fun {z} hz ↦ by
      dsimp only [bwd]; split_ifs with hzM <;>
        [exact ⟨fun _ ↦ hzM, fun _ ↦ ⟨_, rfl⟩⟩;
          exact ⟨fun hm ↦ (hzM (mem_sep.mpr ⟨hz, Or.inr hm⟩)).elim, fun h ↦ (hzM h).elim⟩]
  refine CardEq.of_cardLE_antisymm (CardLE.of_subset fun _ hx ↦ mem_union.mpr (Or.inl hx))
    (cardLE_of_injOn bwd hbwd_mem fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
  by_cases h₁ : z₁ ∈ M
  · have h₂ : z₂ ∈ M := (hbwd_M_iff hz₂).mp (hEq ▸ (hbwd_M_iff hz₁).mpr h₁)
    simp only [bwd, h₁, h₂, ↓reduceDIte] at hEq; exact hidx_inj h₁ h₂ (hd_inj hEq)
  · have h₂ : z₂ ∉ M := fun hm₂ ↦ h₁ ((hbwd_M_iff hz₁).mp (hEq.symm ▸ (hbwd_M_iff hz₂).mpr hm₂))
    simpa only [bwd, h₁, h₂, ↓reduceDIte] using hEq

/-- For any Dedekind-infinite set `A`, `A` is equinumerous to `disjointOmegaCopy A ∪ omega`. -/
theorem cardEq_disjointOmegaCopy_union_omega {A : ZFSet.{u}}
    (hA : IsDedekindInfinite A) : CardEq A (disjointOmegaCopy A ∪ omega) :=
  let hcopy := cardEq_disjointOmegaCopy A
  hcopy.trans (cardEq_union_omega_of_isDedekindInfinite (hcopy.isDedekindInfinite_iff.mp hA))

/-! ### 2. Explicit Injection `seq A → partFinSet (A ∪ omega)` for `A` Disjoint from `omega` -/

private lemma isFiniteSet_of_cardLE_zfOfNat {X : ZFSet.{u}} {m : ℕ}
    (h : CardLE X (zfOfNat.{u} m)) : IsFiniteSet X := by
  obtain ⟨g, hg⟩ := cardLE_iff.mp h
  obtain ⟨hfunc, hinj⟩ := isZFInjection_iff.mp hg
  let T := zfImg (zfOfNat.{u} m) g X
  have hbij : IsZFBijection X T g := isZFBijection_iff.mpr
    ⟨⟨fun p hp ↦ let ⟨a, haX, b, hbm, hEq⟩ := mem_prod.mp (hfunc.1 hp)
        hEq ▸ pair_mem_prod.mpr ⟨haX, mem_zfImg_iff.mpr ⟨hbm, a, haX, hEq ▸ hp⟩⟩, hfunc.2⟩,
      hinj, fun _ hbT ↦ (mem_zfImg_iff.mp hbT).2⟩
  exact (cardEq_iff.mpr ⟨g, hbij⟩).symm.isFiniteSet_iff.mp
    ((isFiniteSet_zfOfNat m).of_subset zfImg_subset)

private lemma isFiniteSet_insert_of_subset_zfOfNat {n : ℕ} {v U : ZFSet.{u}}
    (hU : U ⊆ zfOfNat.{u} n) : IsFiniteSet (insert v U) := by
  classical
  refine isFiniteSet_of_cardLE_zfOfNat (m := n + 1)
    (cardLE_of_injOn (fun z ↦ if z = v then zfOfNat.{u} n else z) (fun z hz ↦ ?_)
      fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
  · split_ifs with hzv
    · exact zfOfNat_mem_zfOfNat_iff.mpr (Nat.lt_succ_self n)
    · exact zfOfNat_subset_zfOfNat_iff.mpr (Nat.le_succ n)
        (hU ((mem_insert_iff.mp hz).resolve_left hzv))
  · split_ifs at hEq with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · exact (lt_irrefl n (zfOfNat_mem_zfOfNat_iff.mp
        (hEq.symm ▸ hU ((mem_insert_iff.mp hz₂).resolve_left h₂)))).elim
    · exact (lt_irrefl n (zfOfNat_mem_zfOfNat_iff.mp
        (hEq ▸ hU ((mem_insert_iff.mp hz₁).resolve_left h₁)))).elim
    · exact hEq

private def extendPartBySingletons (U S π : ZFSet.{u}) : ZFSet.{u} := π ∪ singletons (U \ S)

private lemma extendPartBySingletons_mem_partFinSet {U S π : ZFSet.{u}}
    (hSU : S ⊆ U) (hπ : π ∈ partFinSet S) : extendPartBySingletons U S π ∈ partFinSet U := by
  obtain ⟨hpart, hfin⟩ := mem_partFinSet_iff.mp hπ
  have hne_sub : ∀ P ∈ extendPartBySingletons U S π, P ≠ ∅ ∧ P ⊆ U := fun P hP ↦ by
    rcases mem_union.mp hP with hPπ | hPs
    · exact ⟨hpart.ne_empty hPπ, fun _ hx ↦ hSU (hpart.subset hPπ hx)⟩
    · obtain ⟨x, hxD, rfl⟩ := mem_singletons_iff.mp hPs
      exact ⟨fun h0 ↦ notMem_empty x (h0 ▸ mem_singleton.mpr rfl),
        fun _ hz ↦ mem_singleton.mp hz ▸ (mem_sdiff.mp hxD).1⟩
  refine mem_partFinSet_iff.mpr ⟨isSetPartition_iff.mpr ⟨hne_sub, ext fun x ↦ ?_,
    fun P₁ hP₁ P₂ hP₂ x hx₁ hx₂ ↦ ?_⟩, fun P hP ↦ ?_⟩
  · rw [mem_sUnion]
    refine ⟨fun ⟨P, hP, hxP⟩ ↦ (hne_sub P hP).2 hxP, fun hxU ↦ ?_⟩
    by_cases hxS : x ∈ S
    · obtain ⟨P, hP, hxP⟩ := hpart.exists_mem hxS
      exact ⟨P, mem_union.mpr (Or.inl hP), hxP⟩
    · exact ⟨{x}, mem_union.mpr (Or.inr (mem_singletons_iff.mpr
        ⟨x, mem_sdiff.mpr ⟨hxU, hxS⟩, rfl⟩)), mem_singleton.mpr rfl⟩
  · rcases mem_union.mp hP₁ with h₁ | h₁ <;> rcases mem_union.mp hP₂ with h₂ | h₂
    · exact hpart.eq_of_mem h₁ h₂ hx₁ hx₂
    · obtain ⟨y, hyD, rfl⟩ := mem_singletons_iff.mp h₂
      exact ((mem_sdiff.mp hyD).2 (mem_singleton.mp hx₂ ▸ hpart.subset h₁ hx₁)).elim
    · obtain ⟨y, hyD, rfl⟩ := mem_singletons_iff.mp h₁
      exact ((mem_sdiff.mp hyD).2 (mem_singleton.mp hx₁ ▸ hpart.subset h₂ hx₂)).elim
    · obtain ⟨y₁, _, rfl⟩ := mem_singletons_iff.mp h₁
      obtain ⟨y₂, _, rfl⟩ := mem_singletons_iff.mp h₂
      rw [← mem_singleton.mp hx₁, ← mem_singleton.mp hx₂]
  · exact (mem_union.mp hP).elim (hfin P) fun hPs ↦
      let ⟨_, _, hEq⟩ := mem_singletons_iff.mp hPs; hEq ▸ isFiniteSet_singleton _

private lemma extendPartBySingletons_injOn {U S π₁ π₂ : ZFSet.{u}}
    (h₁ : π₁ ∈ partFinSet S) (h₂ : π₂ ∈ partFinSet S)
    (hEq : extendPartBySingletons U S π₁ = extendPartBySingletons U S π₂) : π₁ = π₂ := by
  have hnot : ∀ {σ P : ZFSet.{u}}, IsSetPartition S σ → P ∈ σ → P ∉ singletons (U \ S) :=
    fun hpart hP hPs ↦ let ⟨_, hyD, hr⟩ := mem_singletons_iff.mp hPs
      (mem_sdiff.mp hyD).2 (hpart.subset hP (hr ▸ mem_singleton.mpr rfl))
  refine ext fun P ↦ ⟨fun hP₁ ↦ ?_, fun hP₂ ↦ ?_⟩
  · have hm : P ∈ extendPartBySingletons U S π₂ := hEq ▸ mem_union.mpr (Or.inl hP₁)
    exact (mem_union.mp hm).resolve_right (hnot (mem_partFinSet_iff.mp h₁).1 hP₁)
  · have hm : P ∈ extendPartBySingletons U S π₁ := hEq.symm ▸ mem_union.mpr (Or.inl hP₂)
    exact (mem_union.mp hm).resolve_right (hnot (mem_partFinSet_iff.mp h₂).1 hP₂)

/-- For every set `A`, `singletons A` is a finite-block partition of `A`. -/
theorem singletons_mem_partFinSet (A : ZFSet.{u}) : singletons A ∈ partFinSet A := by
  have heq : extendPartBySingletons A ∅ ∅ = singletons A := by
    ext P; simp [extendPartBySingletons]
  exact heq ▸ extendPartBySingletons_mem_partFinSet (empty_subset A) (by simp)

private def seqDom (a : ZFSet.{u}) : ZFSet.{u} := omega.sep fun w ↦ ∃ x, pair w x ∈ a

private lemma seqDom_eq_zfOfNat {n : ℕ} {A a : ZFSet.{u}} (ha : IsFunc (zfOfNat.{u} n) A a) :
    seqDom a = zfOfNat.{u} n := ext fun w ↦ by
  rw [seqDom, mem_sep]
  exact ⟨fun ⟨_, _, hwx⟩ ↦ (pair_mem_prod.mp (ha.1 hwx)).1,
    fun hwn ↦ ⟨zfOfNat_subset_omega n hwn, let ⟨x, hwx, _⟩ := ha.2 w hwn; ⟨x, hwx⟩⟩⟩

private def seqValBlock (A a v : ZFSet.{u}) : ZFSet.{u} :=
  insert v ((seqDom a).sep fun u ↦ v = zfEval A a u)

private def seqBlocks (A a : ZFSet.{u}) : ZFSet.{u} :=
  (A ∪ omega).powerset.sep fun P ↦ ∃ w ∈ seqDom a, P = seqValBlock A a (zfEval A a w)

/-- Explicit choice-free map $f \colon \mathrm{seq}(A) \to \mathrm{Part}_{\mathrm{fin}}(A \cup
\omega)$ sending $a = \langle a_0, \dots, a_{n-1}\rangle$ to
$\{\{a_i\} \cup \{j < n : a_i = a_j\} : i < n\} \cup [A \setminus \underline{a}]^1 \cup
[\omega \setminus n]^1$. -/
def seqToPartFin (A a : ZFSet.{u}) : ZFSet.{u} :=
  seqBlocks A a ∪ singletons (A \ seqRange a) ∪ singletons (omega \ seqDom a)

private lemma seqValBlock_subset {n : ℕ} {A a v : ZFSet.{u}}
    (ha : IsFunc (zfOfNat.{u} n) A a) (hv : v ∈ A) :
    seqValBlock A a v ⊆ A ∪ omega := fun _ hz ↦
  (mem_insert_iff.mp hz).elim (fun h ↦ h ▸ mem_union.mpr (Or.inl hv)) fun hzDom ↦
    mem_union.mpr (Or.inr (zfOfNat_subset_omega n (seqDom_eq_zfOfNat ha ▸ (mem_sep.mp hzDom).1)))

private noncomputable def seqBlockTarget (A a : ZFSet.{u}) (n : ℕ) (z : ZFSet.{u}) :
    ZFSet.{u} := by
  classical exact if z ∈ A then if z ∈ seqRange a then seqValBlock A a z else {z}
    else if z ∈ zfOfNat.{u} n then seqValBlock A a (zfEval A a z) else {z}

private lemma seqToPartFin_block_eq {n : ℕ} {A a P z : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) (ha : IsFunc (zfOfNat.{u} n) A a)
    (hP : P ∈ seqToPartFin A a) (hz : z ∈ P) : P = seqBlockTarget A a n z := by
  classical
  have hdom := seqDom_eq_zfOfNat ha
  simp only [seqToPartFin, mem_union] at hP
  rcases hP with (hP1 | hP2) | hP3
  · obtain ⟨_, w, hwDom, rfl⟩ := mem_sep.mp hP1
    have hwn : w ∈ zfOfNat.{u} n := hdom ▸ hwDom
    rcases mem_insert_iff.mp hz with rfl | hzSep
    · simp [seqBlockTarget, zfEval_mem ha hwn, mem_seqRange_iff.mpr ⟨w, pair_zfEval_mem ha hwn⟩]
    · obtain ⟨hzDom, hEqEval⟩ := mem_sep.mp hzSep
      have hzn : z ∈ zfOfNat.{u} n := hdom ▸ hzDom
      simp [seqBlockTarget, show z ∉ A from fun hzA ↦ hdisj z hzA (zfOfNat_subset_omega n hzn),
        hzn, hEqEval]
  · obtain ⟨x, hxDiff, rfl⟩ := mem_singletons_iff.mp hP2; obtain rfl := mem_singleton.mp hz
    simp [seqBlockTarget, (mem_sdiff.mp hxDiff).1, (mem_sdiff.mp hxDiff).2]
  · obtain ⟨w, hwDiff, rfl⟩ := mem_singletons_iff.mp hP3; obtain rfl := mem_singleton.mp hz
    obtain ⟨hwO, hwNotDom⟩ := mem_sdiff.mp hwDiff
    simp [seqBlockTarget, show z ∉ A from fun hzA ↦ hdisj z hzA hwO, hdom ▸ hwNotDom]

/-- When `A` is disjoint from `omega` and `a ∈ seq A`, `seqToPartFin A a` is a finite-block
partition of `A ∪ omega`. -/
theorem seqToPartFin_mem_partFinSet {A a : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) (ha : a ∈ seq A) :
    seqToPartFin A a ∈ partFinSet (A ∪ omega) := by
  obtain ⟨n, hn⟩ := mem_seq_iff.mp ha
  have hdom := seqDom_eq_zfOfNat hn
  have hne_sub : ∀ P ∈ seqToPartFin A a, P ≠ ∅ ∧ P ⊆ A ∪ omega := fun P hP ↦ by
    simp only [seqToPartFin, mem_union] at hP
    rcases hP with (hP1 | hP2) | hP3
    · obtain ⟨hsub, w, _, rfl⟩ := mem_sep.mp hP1
      exact ⟨fun h0 ↦ notMem_empty (zfEval A a w) (h0 ▸ mem_insert _ _), mem_powerset.mp hsub⟩
    · obtain ⟨x, hxDiff, rfl⟩ := mem_singletons_iff.mp hP2
      exact ⟨fun h0 ↦ notMem_empty x (h0 ▸ mem_singleton.mpr rfl),
        fun _ hu ↦ mem_singleton.mp hu ▸ mem_union.mpr (Or.inl (mem_sdiff.mp hxDiff).1)⟩
    · obtain ⟨w, hwDiff, rfl⟩ := mem_singletons_iff.mp hP3
      exact ⟨fun h0 ↦ notMem_empty w (h0 ▸ mem_singleton.mpr rfl),
        fun _ hu ↦ mem_singleton.mp hu ▸ mem_union.mpr (Or.inr (mem_sdiff.mp hwDiff).1)⟩
  refine mem_partFinSet_iff.mpr ⟨isSetPartition_iff.mpr ⟨hne_sub, ext fun z ↦ ?_,
    fun P₁ hP₁ P₂ hP₂ z hz₁ hz₂ ↦
      (seqToPartFin_block_eq hdisj hn hP₁ hz₁).trans
        (seqToPartFin_block_eq hdisj hn hP₂ hz₂).symm⟩, fun P hP ↦ ?_⟩
  · rw [mem_sUnion]
    refine ⟨fun ⟨P, hP, hzP⟩ ↦ (hne_sub P hP).2 hzP, fun hz ↦ ?_⟩
    rcases mem_union.mp hz with hzA | hzO
    · by_cases hzR : z ∈ seqRange a
      · obtain ⟨w, hwz⟩ := mem_seqRange_iff.mp hzR
        have hwn : w ∈ zfOfNat.{u} n := (pair_mem_prod.mp (hn.1 hwz)).1
        refine ⟨seqValBlock A a (zfEval A a w), mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_sep.mpr ⟨mem_powerset.mpr (seqValBlock_subset hn (zfEval_mem hn hwn)),
            w, hdom.symm ▸ hwn, rfl⟩)))), ?_⟩
        rw [zfEval_eq_of_pair_mem hn hwn hwz]; exact mem_insert z _
      · exact ⟨{z}, mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_singletons_iff.mpr ⟨z, mem_sdiff.mpr ⟨hzA, hzR⟩, rfl⟩)))), mem_singleton.mpr rfl⟩
    · by_cases hzn : z ∈ zfOfNat.{u} n
      · have hzDom : z ∈ seqDom a := hdom.symm ▸ hzn
        exact ⟨seqValBlock A a (zfEval A a z), mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_sep.mpr ⟨mem_powerset.mpr (seqValBlock_subset hn (zfEval_mem hn hzn)),
            z, hzDom, rfl⟩)))), mem_insert_of_mem _ (mem_sep.mpr ⟨hzDom, rfl⟩)⟩
      · exact ⟨{z}, mem_union.mpr (Or.inr (mem_singletons_iff.mpr
          ⟨z, mem_sdiff.mpr ⟨hzO, hdom.symm ▸ hzn⟩, rfl⟩)), mem_singleton.mpr rfl⟩
  · simp only [seqToPartFin, mem_union] at hP
    rcases hP with (hP1 | hP2) | hP3
    · obtain ⟨_, _, _, rfl⟩ := mem_sep.mp hP1
      exact isFiniteSet_insert_of_subset_zfOfNat fun _ hu ↦ hdom ▸ (mem_sep.mp hu).1
    · obtain ⟨x, _, rfl⟩ := mem_singletons_iff.mp hP2; exact isFiniteSet_singleton x
    · obtain ⟨w, _, rfl⟩ := mem_singletons_iff.mp hP3; exact isFiniteSet_singleton w

private lemma partBlock_seqToPartFin_zfOfNat {n i : ℕ} {A a : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) (ha : IsFunc (zfOfNat.{u} n) A a) (hi : i < n) :
    partBlock (seqToPartFin A a) (zfOfNat.{u} i) =
      seqValBlock A a (zfEval A a (zfOfNat.{u} i)) := by
  have hpart := (mem_partFinSet_iff.mp (seqToPartFin_mem_partFinSet hdisj
    (mem_seq_iff.mpr ⟨n, ha⟩))).1
  have hin : zfOfNat.{u} i ∈ zfOfNat.{u} n := zfOfNat_mem_zfOfNat_iff.mpr hi
  have hiDom : zfOfNat.{u} i ∈ seqDom a := (seqDom_eq_zfOfNat ha).symm ▸ hin
  exact hpart.partBlock_eq_of_mem
    (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sep.mpr ⟨mem_powerset.mpr
      (seqValBlock_subset ha (zfEval_mem ha hin)), zfOfNat.{u} i, hiDom, rfl⟩)))))
    (mem_insert_of_mem _ (mem_sep.mpr ⟨hiDom, rfl⟩))

private lemma singleton_zfOfNat_mem_seqToPartFin {m : ℕ} {A a : ZFSet.{u}}
    (ha : IsFunc (zfOfNat.{u} m) A a) : {zfOfNat.{u} m} ∈ seqToPartFin A a :=
  mem_union.mpr (Or.inr (mem_singletons_iff.mpr ⟨zfOfNat.{u} m, mem_sdiff.mpr
    ⟨zfOfNat_mem_omega m, by
      rw [seqDom_eq_zfOfNat ha, zfOfNat_mem_zfOfNat_iff]; exact lt_irrefl m⟩, rfl⟩))

private lemma singleton_zfOfNat_notMem_seqToPartFin_of_lt {m n : ℕ} {A b : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) (hb : IsFunc (zfOfNat.{u} n) A b) (hmn : m < n) :
    {zfOfNat.{u} m} ∉ seqToPartFin A b := fun hmem ↦ by
  classical
  have hmn_zf : zfOfNat.{u} m ∈ zfOfNat.{u} n := zfOfNat_mem_zfOfNat_iff.mpr hmn
  have hmNotA : zfOfNat.{u} m ∉ A := fun hmA ↦ hdisj _ hmA (zfOfNat_mem_omega m)
  have hEq := seqToPartFin_block_eq hdisj hb hmem (mem_singleton.mpr rfl)
  simp only [seqBlockTarget, hmNotA, ↓reduceIte, hmn_zf] at hEq
  have hbMem : zfEval A b (zfOfNat.{u} m) ∈ ({zfOfNat.{u} m} : ZFSet.{u}) :=
    hEq.symm ▸ mem_insert _ _
  exact hdisj _ (zfEval_mem hb hmn_zf) ((mem_singleton.mp hbMem).symm ▸ zfOfNat_mem_omega m)

/-- When `A` is disjoint from `omega`, `seqToPartFin A` is injective on `seq A`. -/
theorem seqToPartFin_injOn {A a b : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u}))
    (ha : a ∈ seq A) (hb : b ∈ seq A) (hEq : seqToPartFin A a = seqToPartFin A b) : a = b := by
  obtain ⟨m, hm⟩ := mem_seq_iff.mp ha
  obtain ⟨n, hn⟩ := mem_seq_iff.mp hb
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact (singleton_zfOfNat_notMem_seqToPartFin_of_lt hdisj hn hmn
      (hEq ▸ singleton_zfOfNat_mem_seqToPartFin hm)).elim
  · by_contra hab
    have hex_i : ∃ i < m, zfEval A a (zfOfNat.{u} i) ≠ zfEval A b (zfOfNat.{u} i) := by
      by_contra hall; push Not at hall
      refine hab (ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)
      · obtain ⟨x, hx, _, _, rfl⟩ := mem_prod.mp (hm.1 hp)
        obtain ⟨i, hi, rfl⟩ := mem_zfOfNat_iff.mp hx
        have hy := (zfEval_eq_of_pair_mem hm hx hp).symm.trans (hall i hi)
        exact hy ▸ pair_zfEval_mem hn hx
      · obtain ⟨x, hx, _, _, rfl⟩ := mem_prod.mp (hn.1 hp)
        obtain ⟨i, hi, rfl⟩ := mem_zfOfNat_iff.mp hx
        have hy := (zfEval_eq_of_pair_mem hn hx hp).symm.trans (hall i hi).symm
        exact hy ▸ pair_zfEval_mem hm hx
    obtain ⟨i, hi, hne_i⟩ := hex_i
    let ai := zfEval A a (zfOfNat.{u} i)
    have hai_in_b : ai ∈ seqValBlock A b (zfEval A b (zfOfNat.{u} i)) := by
      rw [← partBlock_seqToPartFin_zfOfNat hdisj hn hi, ← hEq,
        partBlock_seqToPartFin_zfOfNat hdisj hm hi]
      exact mem_insert _ _
    rcases mem_insert_iff.mp hai_in_b with hEq_ab | hDom
    · exact hne_i hEq_ab
    · exact hdisj ai (zfEval_mem hm (zfOfNat_mem_zfOfNat_iff.mpr hi))
        (zfOfNat_subset_omega m (seqDom_eq_zfOfNat hn ▸ (mem_sep.mp hDom).1))
  · exact (singleton_zfOfNat_notMem_seqToPartFin_of_lt hdisj hm hnm
      (hEq.symm ▸ singleton_zfOfNat_mem_seqToPartFin hn)).elim

/-- For any set `A` disjoint from `omega`, `CardLE (seq A) (partFinSet (A ∪ omega))`. -/
theorem cardLE_seq_partFinSet_union_omega_of_disjoint {A : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) : CardLE (seq A) (partFinSet (A ∪ omega)) :=
  cardLE_of_injOn (seqToPartFin A) (fun _ ha ↦ seqToPartFin_mem_partFinSet hdisj ha)
    (fun _ ha _ hb hEq ↦ seqToPartFin_injOn hdisj ha hb hEq)

/-- Every Dedekind-infinite set `A` satisfies `CardLE (seq A) (partFinSet A)`. -/
theorem cardLE_seq_partFinSet_of_isDedekindInfinite {A : ZFSet.{u}}
    (hA : IsDedekindInfinite A) : CardLE (seq A) (partFinSet A) :=
  (((cardEq_disjointOmegaCopy A).seq).cardLE_congr
    (cardEq_disjointOmegaCopy_union_omega hA).partFinSet).mpr
    (cardLE_seq_partFinSet_union_omega_of_disjoint fun _ ↦ disjointOmegaCopy_notMem_omega)

/-! ### 3. Strict Inequality via Transfinite Recursion and Hartogs' Theorem -/

private noncomputable def toZFSetEquivIio (α : Ordinal.{u}) :
    {x : ZFSet.{u} // x ∈ α.toZFSet} ≃ Set.Iio α :=
  ⟨fun x ↦ ⟨x.1.rank, lt_of_lt_of_eq
      (((isOrdinal_toZFSet α).mem x.2).rank_lt_iff_mem (isOrdinal_toZFSet α) |>.mpr x.2)
      (Ordinal.rank_toZFSet α)⟩,
    fun ξ ↦ ⟨ξ.1.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ξ.2⟩,
    fun x ↦ Subtype.ext (((isOrdinal_toZFSet α).mem x.2).toZFSet_rank_eq),
    fun ξ ↦ Subtype.ext (Ordinal.rank_toZFSet ξ.1)⟩

private noncomputable def natOfLtOmega0 {α : Ordinal.{u}} (hα : α < Ordinal.omega0) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp hα)

private lemma natCast_natOfLtOmega0 {α : Ordinal.{u}} (hα : α < Ordinal.omega0) :
    (natOfLtOmega0 hα : Ordinal.{u}) = α := (Classical.choose_spec (Ordinal.lt_omega0.mp hα)).symm

private lemma exists_nat_notMem_of_isFiniteSet {S : ZFSet.{u}} (hS : IsFiniteSet S)
    {d : ℕ → ZFSet.{u}} (hd : Function.Injective d) : ∃ k : ℕ, d k ∉ S := by
  obtain ⟨m, hm⟩ := isFiniteSet_iff.mp hS
  by_contra hall; push Not at hall
  have hle : CardLE (zfOfNat.{u} (m + 1)) S :=
    cardLE_of_coe_embedding ((zfOfNatEquivFin (m + 1)).toEmbedding.trans
      ⟨fun i ↦ ⟨d i.1, hall i.1⟩, fun _ _ hEq ↦ Fin.ext (hd (congrArg Subtype.val hEq))⟩)
  exact Nat.not_succ_le_self m (cardLE_zfOfNat_iff.mp (hle.trans hm.symm.cardLE))

private def seqSingleton (a : ZFSet.{u}) : ZFSet.{u} := {pair (zfOfNat.{u} 0) a}

private lemma seqSingleton_mem_seq {A a : ZFSet.{u}} (ha : a ∈ A) : seqSingleton a ∈ seq A := by
  refine mem_seq_iff.mpr ⟨1, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · exact (mem_singleton.mp hp) ▸
      pair_mem_prod.mpr ⟨zfOfNat_mem_zfOfNat_iff.mpr Nat.zero_lt_one, ha⟩
  · obtain ⟨k, hk, rfl⟩ := mem_zfOfNat_iff.mp hx
    obtain rfl := Nat.lt_one_iff.mp hk
    exact ⟨a, mem_singleton.mpr rfl, fun _ hy ↦ (pair_injective (mem_singleton.mp hy)).2⟩

private lemma mem_seqRange_seqSingleton (a : ZFSet.{u}) : a ∈ seqRange (seqSingleton a) :=
  mem_seqRange_iff.mpr ⟨zfOfNat.{u} 0, mem_singleton.mpr rfl⟩

private def omegaEvenOddPairs : ZFSet.{u} :=
  omega.powerset.sep fun P ↦ ∃ i : ℕ, P = {zfOfNat.{u} (2 * i), zfOfNat.{u} (2 * i + 1)}

private lemma omegaEvenOddPairs_mem_partFinSet : omegaEvenOddPairs.{u} ∈ partFinSet omega := by
  have hpair_sub : ∀ i : ℕ,
      ({zfOfNat.{u} (2 * i), zfOfNat.{u} (2 * i + 1)} : ZFSet.{u}) ⊆ omega := fun i _ hz ↦
    (mem_insert_iff.mp hz).elim (fun h ↦ h ▸ zfOfNat_mem_omega _) fun h ↦
      mem_singleton.mp h ▸ zfOfNat_mem_omega _
  have hchar : ∀ {P z : ZFSet.{u}}, P ∈ omegaEvenOddPairs → z ∈ P →
      ∃ m : ℕ, z = zfOfNat.{u} m ∧
        P = {zfOfNat.{u} (2 * (m / 2)), zfOfNat.{u} (2 * (m / 2) + 1)} := fun hP hzP ↦ by
    obtain ⟨_, i, rfl⟩ := mem_sep.mp hP
    rcases mem_insert_iff.mp hzP with rfl | hz1
    · exact ⟨2 * i, rfl, by simp [show (2 * i) / 2 = i by omega]⟩
    · obtain rfl := mem_singleton.mp hz1
      exact ⟨2 * i + 1, rfl, by simp [show (2 * i + 1) / 2 = i by omega]⟩
  refine mem_partFinSet_iff.mpr ⟨isSetPartition_iff.mpr ⟨fun P hP ↦ ?_, ext fun z ↦ ?_,
    fun P₁ hP₁ P₂ hP₂ z hz₁ hz₂ ↦ ?_⟩, fun P hP ↦ ?_⟩
  · obtain ⟨hsub, i, rfl⟩ := mem_sep.mp hP
    exact ⟨fun h0 ↦ notMem_empty (zfOfNat.{u} (2 * i)) (h0 ▸ mem_insert _ _),
      mem_powerset.mp hsub⟩
  · rw [mem_sUnion]
    refine ⟨fun ⟨P, hP, hzP⟩ ↦ mem_powerset.mp (mem_sep.mp hP).1 hzP, fun hzO ↦ ?_⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hzO; let k := m / 2
    refine ⟨{zfOfNat.{u} (2 * k), zfOfNat.{u} (2 * k + 1)},
      mem_sep.mpr ⟨mem_powerset.mpr (hpair_sub k), k, rfl⟩, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1 <;>
      [exact (by omega : m = 2 * k) ▸ mem_insert _ _;
        exact (by omega : m = 2 * k + 1) ▸ mem_insert_of_mem _ (mem_singleton.mpr rfl)]
  · obtain ⟨m₁, rfl, rfl⟩ := hchar hP₁ hz₁; obtain ⟨m₂, hmEq, rfl⟩ := hchar hP₂ hz₂
    obtain rfl := zfOfNat_inj.mp hmEq; rfl
  · obtain ⟨_, _, rfl⟩ := mem_sep.mp hP; exact isFiniteSet_pair _ _

private def basePairPart (A : ZFSet.{u}) : ZFSet.{u} := singletons A ∪ omegaEvenOddPairs

private lemma basePairPart_mem_partFinSet {A : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) : basePairPart A ∈ partFinSet (A ∪ omega) := by
  have hdiff : (A ∪ omega) \ omega = A := ext fun z ↦ by
    rw [mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun hA ↦ ⟨Or.inl hA, hdisj z hA⟩⟩
  have heq : extendPartBySingletons (A ∪ omega) omega omegaEvenOddPairs = basePairPart A := by
    ext P; simp [extendPartBySingletons, basePairPart, hdiff, or_comm]
  exact heq ▸ extendPartBySingletons_mem_partFinSet
    (fun _ hx ↦ mem_union.mpr (Or.inr hx)) omegaEvenOddPairs_mem_partFinSet

private lemma seqToPartFin_ne_basePairPart {A a : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) (ha : a ∈ seq A) :
    seqToPartFin A a ≠ basePairPart A := fun hEq ↦ by
  obtain ⟨n, hn⟩ := mem_seq_iff.mp ha
  rcases mem_union.mp (hEq ▸ singleton_zfOfNat_mem_seqToPartFin hn) with hPA | hPO
  · obtain ⟨x, hxA, hxEq⟩ := mem_singletons_iff.mp hPA
    exact hdisj x hxA (mem_singleton.mp (hxEq ▸ mem_singleton.mpr rfl) ▸ zfOfNat_mem_omega n)
  · obtain ⟨_, i, hiEq⟩ := mem_sep.mp hPO
    have e0 := zfOfNat_inj.mp (mem_singleton.mp (hiEq ▸ mem_insert _ _) :
      zfOfNat.{u} (2 * i) = zfOfNat.{u} n)
    have e1 := zfOfNat_inj.mp (mem_singleton.mp
      (hiEq ▸ mem_insert_of_mem _ (mem_singleton.mpr rfl)) :
      zfOfNat.{u} (2 * i + 1) = zfOfNat.{u} n)
    omega

private noncomputable def omegaStageSeq (A g : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => zfEval (seq A) g (basePairPart A)
  | n + 1 => zfEval (seq A) g (seqToPartFin A (omegaStageSeq A g n))

private lemma omegaStageSeq_mem_and_injective {A g : ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u}))
    (hg : IsZFInjection (partFinSet (A ∪ omega)) (seq A) g) :
    (∀ n, omegaStageSeq A g n ∈ seq A) ∧ Function.Injective (omegaStageSeq A g) := by
  have hg_f := (isZFInjection_iff.mp hg).1
  have hmem : ∀ n, omegaStageSeq A g n ∈ seq A := fun n ↦ by
    induction n with
    | zero => exact zfEval_mem hg_f (basePairPart_mem_partFinSet hdisj)
    | succ _ ih => exact zfEval_mem hg_f (seqToPartFin_mem_partFinSet hdisj ih)
  have hlt_ne : ∀ m k : ℕ, m < k → omegaStageSeq A g m ≠ omegaStageSeq A g k := by
    intro m; induction m with
    | zero =>
      rintro (_ | d) hlt hEq <;> [omega; exact seqToPartFin_ne_basePairPart hdisj (hmem d)
        (zfEval_inj_of_isZFInjection hg (basePairPart_mem_partFinSet hdisj)
          (seqToPartFin_mem_partFinSet hdisj (hmem d)) hEq).symm]
    | succ m ih =>
      rintro (_ | d) hlt hEq <;> [omega; exact ih d (Nat.lt_of_succ_lt_succ hlt)
        (seqToPartFin_injOn hdisj (hmem m) (hmem d) (zfEval_inj_of_isZFInjection hg
          (seqToPartFin_mem_partFinSet hdisj (hmem m))
          (seqToPartFin_mem_partFinSet hdisj (hmem d)) hEq))]
  refine ⟨hmem, fun m k hEq ↦ ?_⟩
  rcases lt_trichotomy m k with hlt | rfl | hgt <;>
    [exact (hlt_ne m k hlt hEq).elim; rfl; exact (hlt_ne k m hgt hEq.symm).elim]

private noncomputable def prevSeqSet (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u}) :
    ZFSet.{u} := ZFSet.range fun t : α.ToType ↦ sPrev ((Ordinal.ToType.mk (o := α)).symm t)

private lemma mem_prevSeqSet_iff {α : Ordinal.{u}} {sPrev : Set.Iio α → ZFSet.{u}}
    {x : ZFSet.{u}} : x ∈ prevSeqSet α sPrev ↔ ∃ ι : Set.Iio α, sPrev ι = x := by
  rw [prevSeqSet, mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨(Ordinal.ToType.mk (o := α)).symm t, ht⟩,
    fun ⟨ι, hι⟩ ↦ ⟨Ordinal.ToType.mk ι, by simpa using hι⟩⟩

private noncomputable def supportSet (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u}) :
    ZFSet.{u} :=
  sUnion (ZFSet.range fun t : α.ToType ↦ seqRange (sPrev ((Ordinal.ToType.mk (o := α)).symm t)))

private lemma mem_supportSet_iff {α : Ordinal.{u}} {sPrev : Set.Iio α → ZFSet.{u}}
    {z : ZFSet.{u}} : z ∈ supportSet α sPrev ↔ ∃ ι : Set.Iio α, z ∈ seqRange (sPrev ι) := by
  rw [supportSet, mem_sUnion]; simp only [mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨(Ordinal.ToType.mk (o := α)).symm t, ht⟩,
    fun ⟨ι, hι⟩ ↦ ⟨Ordinal.ToType.mk ι, by simpa using hι⟩⟩

private lemma supportSet_subset {A : ZFSet.{u}} {α : Ordinal.{u}}
    {sPrev : Set.Iio α → ZFSet.{u}} (hs_mem : ∀ ι : Set.Iio α, sPrev ι ∈ seq A) :
    supportSet α sPrev ⊆ A := fun _ hz ↦
  let ⟨ι, hι⟩ := mem_supportSet_iff.mp hz; seqRange_subset_of_mem_seq (hs_mem ι) hι

private lemma prevSeqSet_subset_seq_supportSet {A : ZFSet.{u}} {α : Ordinal.{u}}
    {sPrev : Set.Iio α → ZFSet.{u}} (hs_mem : ∀ ι : Set.Iio α, sPrev ι ∈ seq A) :
    prevSeqSet α sPrev ⊆ seq (supportSet α sPrev) := fun _ hx ↦ by
  obtain ⟨ι, rfl⟩ := mem_prevSeqSet_iff.mp hx; obtain ⟨k, hk⟩ := mem_seq_iff.mp (hs_mem ι)
  refine mem_seq_iff.mpr ⟨k, fun p hp ↦ ?_, hk.2⟩
  obtain ⟨u, hu, _, _, rfl⟩ := mem_prod.mp (hk.1 hp)
  exact pair_mem_prod.mpr ⟨hu, mem_supportSet_iff.mpr ⟨ι, mem_seqRange_iff.mpr ⟨u, hp⟩⟩⟩

private noncomputable def firstStage (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u})
    (z : ZFSet.{u}) : Ordinal.{u} :=
  sInf {ι : Ordinal.{u} | ∃ h : ι < α, z ∈ seqRange (sPrev ⟨ι, h⟩)}

private lemma firstStage_spec {α : Ordinal.{u}} {sPrev : Set.Iio α → ZFSet.{u}}
    {z : ZFSet.{u}} (hz : z ∈ supportSet α sPrev) :
    ∃ hlt : firstStage α sPrev z < α, z ∈ seqRange (sPrev ⟨firstStage α sPrev z, hlt⟩) ∧
      ∀ ι : Set.Iio α, z ∈ seqRange (sPrev ι) → firstStage α sPrev z ≤ ι.1 := by
  obtain ⟨ι₀, hι₀⟩ := mem_supportSet_iff.mp hz
  obtain ⟨hlt, hmem⟩ := csInf_mem (⟨ι₀.1, ι₀.2, hι₀⟩ :
    ({ι : Ordinal.{u} | ∃ h : ι < α, z ∈ seqRange (sPrev ⟨ι, h⟩)}).Nonempty)
  exact ⟨hlt, hmem, fun ι h ↦ csInf_le' ⟨ι.2, h⟩⟩

private noncomputable def firstPos (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u})
    (z : ZFSet.{u}) : ℕ := by
  classical exact
    if hex : ∃ j : ℕ, ∃ h : firstStage α sPrev z < α,
        pair (zfOfNat.{u} j) z ∈ sPrev ⟨firstStage α sPrev z, h⟩ then Nat.find hex else 0

private lemma firstPos_spec {A : ZFSet.{u}} {α : Ordinal.{u}} {sPrev : Set.Iio α → ZFSet.{u}}
    (hs_mem : ∀ ι : Set.Iio α, sPrev ι ∈ seq A) {z : ZFSet.{u}} (hz : z ∈ supportSet α sPrev) :
    ∃ hlt : firstStage α sPrev z < α,
      pair (zfOfNat.{u} (firstPos α sPrev z)) z ∈ sPrev ⟨firstStage α sPrev z, hlt⟩ := by
  classical
  obtain ⟨hlt, hzR, _⟩ := firstStage_spec hz
  obtain ⟨_, hk⟩ := mem_seq_iff.mp (hs_mem ⟨firstStage α sPrev z, hlt⟩)
  obtain ⟨u, huz⟩ := mem_seqRange_iff.mp hzR
  obtain ⟨j, _, rfl⟩ := mem_zfOfNat_iff.mp (pair_mem_prod.mp (hk.1 huz)).1
  have hex : ∃ j : ℕ, ∃ h : firstStage α sPrev z < α,
      pair (zfOfNat.{u} j) z ∈ sPrev ⟨firstStage α sPrev z, h⟩ := ⟨j, hlt, huz⟩
  simp only [firstPos, hex, ↓reduceDIte]; exact Nat.find_spec hex

private def supportLt (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u})
    (x y : {z : ZFSet.{u} // z ∈ supportSet α sPrev}) : Prop :=
  firstStage α sPrev x.1 < firstStage α sPrev y.1 ∨
    (firstStage α sPrev x.1 = firstStage α sPrev y.1 ∧
      firstPos α sPrev x.1 < firstPos α sPrev y.1)

private noncomputable def ordLexCode (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u})
    (z : ZFSet.{u}) : Ordinal.{u} :=
  Ordinal.omega0 * firstStage α sPrev z + (firstPos α sPrev z : Ordinal.{u})

private lemma supportLt_iff_ordLexCode_lt {α : Ordinal.{u}} {sPrev : Set.Iio α → ZFSet.{u}}
    (x y : {z : ZFSet.{u} // z ∈ supportSet α sPrev}) :
    supportLt α sPrev x y ↔ ordLexCode α sPrev x.1 < ordLexCode α sPrev y.1 := by
  have hstep : ∀ {i₁ i₂ : Ordinal.{u}} (j₁ j₂ : ℕ), i₁ < i₂ →
      Ordinal.omega0 * i₁ + (j₁ : Ordinal.{u}) < Ordinal.omega0 * i₂ + (j₂ : Ordinal.{u}) :=
    fun {i₁ i₂} j₁ j₂ hi ↦ by
      have h1 : Ordinal.omega0 * i₁ + (j₁ : Ordinal.{u}) < Ordinal.omega0 * (i₁ + 1) := by
        rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 j₁)
      exact (h1.trans_le (mul_le_mul_right (Order.add_one_le_of_lt hi) Ordinal.omega0)).trans_le
        le_self_add
  refine ⟨fun h ↦ h.elim (hstep _ _) fun ⟨hEq, hj⟩ ↦ by
      dsimp only [ordLexCode]; rw [hEq]; exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hj),
    fun hlt ↦ ?_⟩
  rcases lt_trichotomy (firstStage α sPrev x.1) (firstStage α sPrev y.1) with hi | hEq | hi'
  · exact Or.inl hi
  · refine Or.inr ⟨hEq, ?_⟩
    dsimp only [ordLexCode] at hlt; rw [hEq] at hlt
    exact Nat.cast_lt.mp ((add_lt_add_iff_left _).mp hlt)
  · exact (lt_asymm hlt (hstep _ _ hi')).elim

private lemma exists_infinite_ordinal_cardEq_supportSet {A : ZFSet.{u}} {α : Ordinal.{u}}
    {sPrev : Set.Iio α → ZFSet.{u}} (hs_mem : ∀ ι : Set.Iio α, sPrev ι ∈ seq A)
    (hinf : ¬ IsFiniteSet (supportSet α sPrev)) :
    ∃ δ : Ordinal.{u}, Ordinal.omega0 ≤ δ ∧ CardEq (supportSet α sPrev) δ.toZFSet := by
  have hcode_lt : ∀ x : {z : ZFSet.{u} // z ∈ supportSet α sPrev},
      ordLexCode α sPrev x.1 < Ordinal.omega0 * α := fun x ↦ by
    obtain ⟨hlt, _, _⟩ := firstStage_spec x.2
    have h1 : ordLexCode α sPrev x.1 < Ordinal.omega0 * (firstStage α sPrev x.1 + 1) := by
      dsimp only [ordLexCode]; rw [mul_add, mul_one]
      exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
    exact h1.trans_le (mul_le_mul_right (Order.add_one_le_of_lt hlt) Ordinal.omega0)
  let toLexType : {z : ZFSet.{u} // z ∈ supportSet α sPrev} → (Ordinal.omega0 * α).ToType :=
    fun x ↦ Ordinal.ToType.mk ⟨ordLexCode α sPrev x.1, hcode_lt x⟩
  have hlex_inj : Function.Injective toLexType := fun x₁ x₂ hEq ↦ by
    have hcodeEq : ordLexCode α sPrev x₁.1 = ordLexCode α sPrev x₂.1 :=
      congrArg Subtype.val ((Ordinal.ToType.mk (o := Ordinal.omega0 * α)).injective hEq)
    have hn₁ : ¬ supportLt α sPrev x₁ x₂ := by rw [supportLt_iff_ordLexCode_lt, hcodeEq]; simp
    have hn₂ : ¬ supportLt α sPrev x₂ x₁ := by rw [supportLt_iff_ordLexCode_lt, hcodeEq]; simp
    have hsEq : firstStage α sPrev x₁.1 = firstStage α sPrev x₂.1 :=
      le_antisymm (not_lt.mp fun h ↦ hn₂ (Or.inl h)) (not_lt.mp fun h ↦ hn₁ (Or.inl h))
    have hpEq : firstPos α sPrev x₁.1 = firstPos α sPrev x₂.1 :=
      le_antisymm (not_lt.mp fun h ↦ hn₂ (Or.inr ⟨hsEq.symm, h⟩))
        (not_lt.mp fun h ↦ hn₁ (Or.inr ⟨hsEq, h⟩))
    obtain ⟨hlt₁, hm₁⟩ := firstPos_spec hs_mem x₁.2
    obtain ⟨hlt₂, hm₂⟩ := firstPos_spec hs_mem x₂.2
    obtain ⟨_, hk⟩ := mem_seq_iff.mp (hs_mem ⟨firstStage α sPrev x₁.1, hlt₁⟩)
    have hsubEq : (⟨firstStage α sPrev x₁.1, hlt₁⟩ : Set.Iio α) =
        ⟨firstStage α sPrev x₂.1, hlt₂⟩ := Subtype.ext hsEq
    have hm₂' : pair (zfOfNat.{u} (firstPos α sPrev x₁.1)) x₂.1 ∈
        sPrev ⟨firstStage α sPrev x₁.1, hlt₁⟩ := by rw [hpEq, hsubEq]; exact hm₂
    exact Subtype.ext ((hk.2 _ (pair_mem_prod.mp (hk.1 hm₁)).1).unique hm₁ hm₂')
  let R : Type u := Set.range toLexType
  have hwoR : IsWellOrder R (· < ·) := Subtype.val_injective.isWellOrder (· < ·)
  let δ : Ordinal.{u} := @Ordinal.type R (· < ·) hwoR
  let eRange : {z : ZFSet.{u} // z ∈ supportSet α sPrev} ≃ R :=
    Equiv.ofBijective (fun x ↦ ⟨toLexType x, x, rfl⟩)
      ⟨fun _ _ h ↦ hlex_inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  have hcardEq : CardEq (supportSet α sPrev) δ.toZFSet :=
    cardEq_of_coe_equiv <| eRange.trans <|
      (@Ordinal.enum R (· < ·) hwoR).toEquiv.symm.trans (toZFSetEquivIio δ).symm
  exact ⟨δ, isInfiniteSet_toZFSet_iff.mp (hcardEq.isInfiniteSet_iff.mp
    (isInfiniteSet_iff.mpr hinf)), hcardEq⟩

private noncomputable def transfiniteStep (A g : ZFSet.{u}) (d : ℕ → ZFSet.{u})
    (α : Ordinal.{u}) (sPrev : Set.Iio α → ZFSet.{u}) : ZFSet.{u} := by
  classical
  let S := supportSet α sPrev
  exact if _ : IsFiniteSet S then
    if hex : ∃ k : ℕ, d k ∉ S then seqSingleton (d (Nat.find hex)) else ∅
  else
    let F : ZFSet.{u} → ZFSet.{u} :=
      fun π ↦ zfEval (seq A) g (extendPartBySingletons (A ∪ omega) S π)
    let B := (partFinSet S).sep fun π ↦ F π ∈ prevSeqSet α sPrev
    let Y := partFinSet S \ B
    if hex_p : ∃ p : ZFSet.{u}, IsZFBijection (partFinSet S) Y p then
      F (zfEval Y (Classical.choose hex_p) (singletons S))
    else ∅

private lemma transfiniteStep_spec {A g : ZFSet.{u}} {d : ℕ → ZFSet.{u}}
    (hd_mem : ∀ k, d k ∈ A) (hd_inj : Function.Injective d)
    (hg : IsZFInjection (partFinSet (A ∪ omega)) (seq A) g)
    {α : Ordinal.{u}} {sPrev : Set.Iio α → ZFSet.{u}}
    (hs_mem : ∀ ι : Set.Iio α, sPrev ι ∈ seq A) (hs_inj : Function.Injective sPrev) :
    transfiniteStep A g d α sPrev ∈ seq A ∧
      ∀ ι : Set.Iio α, transfiniteStep A g d α sPrev ≠ sPrev ι := by
  classical
  let S := supportSet α sPrev
  by_cases hfin : IsFiniteSet S
  · have hex : ∃ k : ℕ, d k ∉ S := exists_nat_notMem_of_isFiniteSet hfin hd_inj
    have hstep_eq : transfiniteStep A g d α sPrev = seqSingleton (d (Nat.find hex)) := by
      simp only [transfiniteStep, S, hfin, ↓reduceDIte, hex]
    rw [hstep_eq]
    exact ⟨seqSingleton_mem_seq (hd_mem _), fun ι hEq ↦
      Nat.find_spec hex (mem_supportSet_iff.mpr ⟨ι, hEq ▸ mem_seqRange_seqSingleton _⟩)⟩
  · obtain ⟨δ, hδ, hS_eq⟩ := exists_infinite_ordinal_cardEq_supportSet hs_mem hfin
    have hg_f := (isZFInjection_iff.mp hg).1
    have hS_sub : S ⊆ A ∪ omega := fun _ hz ↦ mem_union.mpr (Or.inl (supportSet_subset hs_mem hz))
    let F : ZFSet.{u} → ZFSet.{u} :=
      fun π ↦ zfEval (seq A) g (extendPartBySingletons (A ∪ omega) S π)
    have hF_mem : ∀ {π : ZFSet.{u}}, π ∈ partFinSet S → F π ∈ seq A := fun hπ ↦
      zfEval_mem hg_f (extendPartBySingletons_mem_partFinSet hS_sub hπ)
    have hF_inj : ∀ {π₁ π₂ : ZFSet.{u}}, π₁ ∈ partFinSet S → π₂ ∈ partFinSet S →
        F π₁ = F π₂ → π₁ = π₂ := fun h₁ h₂ hEq ↦
      extendPartBySingletons_injOn h₁ h₂ (zfEval_inj_of_isZFInjection hg
        (extendPartBySingletons_mem_partFinSet hS_sub h₁)
        (extendPartBySingletons_mem_partFinSet hS_sub h₂) hEq)
    let prev := prevSeqSet α sPrev
    let B := (partFinSet S).sep fun π ↦ F π ∈ prev
    let Y := partFinSet S \ B
    have hα_prev : CardEq α.toZFSet prev := cardEq_of_coe_equiv <| (toZFSetEquivIio α).trans <|
      Equiv.ofBijective (fun ι ↦ ⟨sPrev ι, mem_prevSeqSet_iff.mpr ⟨ι, rfl⟩⟩)
        ⟨fun _ _ h ↦ hs_inj (congrArg Subtype.val h),
          fun ⟨_, hx⟩ ↦ let ⟨ι, hι⟩ := mem_prevSeqSet_iff.mp hx; ⟨ι, Subtype.ext hι⟩⟩
    have hB_le_prev : CardLE B prev := cardLE_of_injOn F (fun _ hπB ↦ (mem_sep.mp hπB).2)
      (fun _ h₁ _ h₂ hEq ↦ hF_inj (mem_sep.mp h₁).1 (mem_sep.mp h₂).1 hEq)
    have hα_le_δ : CardLE α.toZFSet δ.toZFSet :=
      (hα_prev.cardLE.trans (CardLE.of_subset (prevSeqSet_subset_seq_supportSet hs_mem))).trans
        (hS_eq.seq.trans (cardEq_toZFSet_seq hδ).symm).cardLE
    have hY_eq : CardEq (partFinSet S) Y :=
      cardEq_sdiff_of_cardEq_powerset_of_cardLE hδ sep_subset
        (hS_eq.partFinSet.trans (cardEq_partFinSet_powerset_toZFSet hδ))
        (hB_le_prev.trans (hα_prev.symm.cardLE.trans hα_le_δ))
    have hex_p : ∃ p : ZFSet.{u}, IsZFBijection (partFinSet S) Y p := cardEq_iff.mp hY_eq
    have hstep_eq : transfiniteStep A g d α sPrev =
        F (zfEval Y (Classical.choose hex_p) (singletons S)) := by
      simp only [transfiniteStep, S, F, B, Y, prev, hfin, ↓reduceDIte, hex_p]
    rw [hstep_eq]
    have hp_f := (isZFBijection_iff.mp (Classical.choose_spec hex_p)).1
    obtain ⟨hπ_part, hπ_notB⟩ := mem_sdiff.mp (zfEval_mem hp_f (singletons_mem_partFinSet S))
    exact ⟨hF_mem hπ_part, fun ι hEq ↦
      hπ_notB (mem_sep.mpr ⟨hπ_part, hEq ▸ mem_prevSeqSet_iff.mpr ⟨ι, rfl⟩⟩)⟩

private noncomputable def transfiniteSeq (A g : ZFSet.{u}) (d : ℕ → ZFSet.{u}) :
    Ordinal.{u} → ZFSet.{u} :=
  WellFounded.fix wellFounded_lt fun α rec ↦
    if hlt : α < Ordinal.omega0 then omegaStageSeq A g (natOfLtOmega0 hlt)
    else transfiniteStep A g d α (fun ι ↦ rec ι.1 ι.2)

private lemma transfiniteSeq_lt_omega0 {A g : ZFSet.{u}} {d : ℕ → ZFSet.{u}}
    {α : Ordinal.{u}} (hlt : α < Ordinal.omega0) :
    transfiniteSeq A g d α = omegaStageSeq A g (natOfLtOmega0 hlt) := by
  rw [transfiniteSeq, WellFounded.fix_eq]; simp [hlt]

private lemma transfiniteSeq_mem_and_injective {A g : ZFSet.{u}} {d : ℕ → ZFSet.{u}}
    (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u}))
    (hd_mem : ∀ k, d k ∈ A) (hd_inj : Function.Injective d)
    (hg : IsZFInjection (partFinSet (A ∪ omega)) (seq A) g) :
    (∀ α, transfiniteSeq A g d α ∈ seq A) ∧ Function.Injective (transfiniteSeq A g d) := by
  obtain ⟨hom_mem, hom_inj⟩ := omegaStageSeq_mem_and_injective hdisj hg
  have hind : ∀ α : Ordinal.{u}, transfiniteSeq A g d α ∈ seq A ∧
      ∀ β < α, transfiniteSeq A g d α ≠ transfiniteSeq A g d β := fun α ↦
    WellFounded.induction (C := fun α ↦ transfiniteSeq A g d α ∈ seq A ∧
        ∀ β < α, transfiniteSeq A g d α ≠ transfiniteSeq A g d β) wellFounded_lt α fun α ih ↦ by
    rcases lt_or_ge α Ordinal.omega0 with hlt | hge
    · rw [transfiniteSeq_lt_omega0 hlt]
      refine ⟨hom_mem _, fun β hβα hEq ↦ ?_⟩
      have hβlt : β < Ordinal.omega0 := hβα.trans hlt
      rw [transfiniteSeq_lt_omega0 hβlt] at hEq
      have hnEq : (natOfLtOmega0 hlt : Ordinal.{u}) = (natOfLtOmega0 hβlt : Ordinal.{u}) :=
        congrArg Nat.cast (hom_inj hEq)
      rw [natCast_natOfLtOmega0, natCast_natOfLtOmega0] at hnEq
      exact (ne_of_gt hβα) hnEq
    · have hge_eq : transfiniteSeq A g d α =
          transfiniteStep A g d α (fun ι ↦ transfiniteSeq A g d ι.1) := by
        rw [transfiniteSeq, WellFounded.fix_eq]; simp [not_lt.mpr hge]
      rw [hge_eq]
      have hs_inj : Function.Injective (fun ι : Set.Iio α ↦ transfiniteSeq A g d ι.1) :=
        fun ι₁ ι₂ hEq ↦ by
          rcases lt_trichotomy ι₁.1 ι₂.1 with hlt | heq | hgt <;>
            [exact ((ih ι₂.1 ι₂.2).2 ι₁.1 hlt hEq.symm).elim; exact Subtype.ext heq;
              exact ((ih ι₁.1 ι₁.2).2 ι₂.1 hgt hEq).elim]
      have hspec := transfiniteStep_spec hd_mem hd_inj hg (fun ι ↦ (ih ι.1 ι.2).1) hs_inj
      exact ⟨hspec.1, fun β hβα ↦ hspec.2 ⟨β, hβα⟩⟩
  refine ⟨fun α ↦ (hind α).1, fun α₁ α₂ hEq ↦ ?_⟩
  rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt <;>
    [exact ((hind α₂).2 α₁ hlt hEq.symm).elim; rfl; exact ((hind α₁).2 α₂ hgt hEq).elim]

/-- For any Dedekind-infinite set `A` disjoint from `omega`, `seq A` has strictly smaller
cardinality than `partFinSet (A ∪ omega)` in $\mathrm{ZF}$. -/
theorem cardLT_seq_partFinSet_union_omega_of_disjoint {A : ZFSet.{u}}
    (hA : IsDedekindInfinite A) (hdisj : ∀ x ∈ A, x ∉ (omega : ZFSet.{u})) :
    CardLT (seq A) (partFinSet (A ∪ omega)) := by
  refine cardLT_iff_cardLE_and_not_cardLE.mpr
    ⟨cardLE_seq_partFinSet_union_omega_of_disjoint hdisj, fun hle ↦ ?_⟩
  obtain ⟨g, hg⟩ := cardLE_iff.mp hle
  obtain ⟨e, he⟩ := cardLE_iff.mp (isDedekindInfinite_iff.mp hA)
  have he_f := (isZFInjection_iff.mp he).1
  let d : ℕ → ZFSet.{u} := fun k ↦ zfEval A e (zfOfNat.{u} k)
  have hd_mem : ∀ k, d k ∈ A := fun k ↦ zfEval_mem he_f (zfOfNat_mem_omega k)
  have hd_inj : Function.Injective d := fun k₁ k₂ hEq ↦ zfOfNat_inj.mp
    (zfEval_inj_of_isZFInjection he (zfOfNat_mem_omega k₁) (zfOfNat_mem_omega k₂) hEq)
  exact not_exists_injective_ordinal_to_zfSet (seq A)
    ⟨transfiniteSeq A g d, transfiniteSeq_mem_and_injective hdisj hd_mem hd_inj hg⟩

/-- Every Dedekind-infinite set `A` in `ZFSet.{u}` satisfies `CardLT (seq A) (partFinSet A)`
($|\mathrm{seq}(A)| < |\mathrm{Part}_{\mathrm{fin}}(A)|$). -/
theorem cardLT_seq_partFinSet_of_isDedekindInfinite {A : ZFSet.{u}}
    (hA : IsDedekindInfinite A) : CardLT (seq A) (partFinSet A) :=
  let hcopy := cardEq_disjointOmegaCopy A
  ((hcopy.seq).cardLT_congr (cardEq_disjointOmegaCopy_union_omega hA).partFinSet).mpr
    (cardLT_seq_partFinSet_union_omega_of_disjoint
      (hcopy.isDedekindInfinite_iff.mp hA) fun _ ↦ disjointOmegaCopy_notMem_omega)

/-- Concrete non-vacuity witness on `ZFSet.omega`:
`CardLT (seq omega) (partFinSet omega)`. -/
theorem cardLT_seq_partFinSet_omega :
    CardLT (seq (omega : ZFSet.{u})) (partFinSet omega) :=
  cardLT_seq_partFinSet_of_isDedekindInfinite isDedekindInfinite_omega

end Papers.arxiv_2312_01333
