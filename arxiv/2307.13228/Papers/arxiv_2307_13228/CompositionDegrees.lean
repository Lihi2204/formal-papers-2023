module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.Composition
public import Papers.arxiv_2307_13228.BasicExamples

/-!
# Variations of Rigidity: Degrees of Rigidity for Compositions and Errata Counterexamples

Formalization of Theorems 5.3 and 5.4, Corollary 5.5, and Theorem 5.6, together with the
counterexamples for the printed finiteness/infiniteness side conditions of Theorems 5.3, 5.4,
and 5.6 (`arXiv:2307.13228v1`, `main.tex:1046-1247`).

## Main declarations

- Existential degrees for compositions (Theorems 5.3 and 5.4):
  `rigidityDeg_comp_existsQ_of_isRigid`, `rigidityDeg_comp_existsQ_of_not_isRigid`,
  `rigidityDeg_comp_existsQ_lt_top_iff_of_isRigid`,
  `rigidityDeg_comp_existsQ_lt_top_iff_of_not_isRigid`, `th_comp1`, `th_comp1_lt_top_iff`,
  `th_comp2`, `th_comp2_lt_top_iff`.
- Errata counterexamples for Theorems 5.3 and 5.4:
  `th_comp1_infinite_rigid_counterexample`, `th_comp2_infinite_rigid_counterexample`.
- Universal zero-rigidity criterion (Corollary 5.5): `cor_zero`.
- Universal degrees for compositions (Theorem 5.6) and erratum counterexample:
  `th_comp3_eq_a`, `th_comp3_eq_b`, `th_comp3_eq_c`, `th_comp3_eq_d`, `th_comp3_lt_top_iff`,
  `th_comp3_finiteM_infiniteN_counterexample`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Section 5
  (`main.tex:1046-1247`), Theorems 5.3, 5.4,
  Corollary 5.5, and Theorem 5.6.

## Formalization Notes

- Theorems 5.3 and 5.4 (`main.tex:1055-1061, 1092-1098`): in the "In particular" clause when
  `N` is rigid, `degExists(M[N])` is finite iff `degExists(M)` is finite (`N` may be infinite);
  witnessed by `M = (Fin 2, Language.empty)` and `N = (ℕ, ≤)`.
- Theorem 5.6 (`main.tex:1133`): clause `(2)(ii)` requires only `degForall(M) = 1` and
  `degForall(N) = 0`, without `Infinite M`; `M = (Fin 2, Language.empty)` and `N = (ℕ, ≤)` satisfy
  `0 < degForall(M[N]) = 1 < ⊤` while falsifying all four literal printed clauses `(i)-(iv)`.
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language
open scoped Papers.arxiv_2307_13228

section RigidityHelpers

universe u v w

private lemma isRigidOver_univ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (s : RigidityMode) : IsRigidOver L M s Set.univ := by
  cases s with
  | sem =>
    rw [isRigidOver_sem, isSemanticallyRigidOver_iff]
    exact fun _ hf x ↦ hf x (Set.mem_univ x)
  | synt =>
    rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
    exact Set.eq_univ_of_univ_subset ((L.dcl M).le_closure Set.univ)

private lemma isRigidOver_of_isRigid {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {s : RigidityMode} (h : IsRigid L M s) (A : Set M) : IsRigidOver L M s A :=
  ((isRigid_iff s).mp h).mono (Set.empty_subset A)

private lemma isRigidOver_subsingleton {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Subsingleton M] (s : RigidityMode) (A : Set M) : IsRigidOver L M s A := by
  cases s with
  | sem =>
    rw [isRigidOver_sem, isSemanticallyRigidOver_iff]
    exact fun _ _ x ↦ Subsingleton.elim _ x
  | synt =>
    refine IsRigidOver.mono ?_ (Set.empty_subset A)
    rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [mem_dcl_iff, Set.Definable₁]
    have hx : ({x} : Set M) = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x
    rw [hx]
    exact Set.definable_univ

private lemma isRigid_of_isEmpty {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [IsEmpty M] (s : RigidityMode) : IsRigid L M s := by
  cases s with
  | sem =>
    rw [isRigid_iff, isRigidOver_sem, isSemanticallyRigidOver_iff]
    exact fun _ _ x ↦ isEmptyElim x
  | synt =>
    rw [isRigid_iff, isRigidOver_synt, isSyntacticallyRigidOver_iff]
    exact Set.eq_univ_of_forall fun x ↦ isEmptyElim x

private lemma existsQ_le_forallQ (L : Language.{u, v}) (X : Type w) [L.Structure X]
    (s : RigidityMode) : rigidityDeg L X .existsQ s ≤ rigidityDeg L X .forallQ s := by
  cases s with
  | sem =>
    simpa [degExistsSem_eq, degForallSem_eq] using
      degExistsSem_le_degForallSem (L := L) (M := X)
  | synt =>
    simpa [degExistsSynt_eq, degForallSynt_eq] using
      degExistsSynt_le_degForallSynt (L := L) (M := X)

end RigidityHelpers

/-! ### 1. Existential Rigidity Degrees for Compositions (Theorems 5.3 and 5.4) -/

section ExistsDegrees

universe u₁ v₁ u₂ v₂ w₁ w₂

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}
  [L₁.IsRelational] [L₂.IsRelational] [L₁.Structure M] [L₂.Structure N]

private lemma fiber_card_le_sum [DecidableEq M] [DecidableEq N] {Sfin : Finset (M × N)} (a : M) :
    ((Sfin.filter (fun p : M × N ↦ p.1 = a)).image Prod.snd : Set N) =
      {y : N | (a, y) ∈ (Sfin : Set (M × N))} := by
  ext y
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨a', y'⟩, ⟨hps, hpa⟩, hpy⟩ ↦ by subst hpa hpy; exact hps,
    fun h ↦ ⟨(a, y), ⟨h, rfl⟩, rfl⟩⟩

private lemma encard_fiber_eq_filter_card [DecidableEq M] {Sfin : Finset (M × N)} (a : M) :
    {y : N | (a, y) ∈ (Sfin : Set (M × N))}.encard =
      ((Sfin.filter (fun p : M × N ↦ p.1 = a)).card : ℕ∞) := by
  classical
  rw [← fiber_card_le_sum a, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
  refine Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) hpq

private lemma mul_card_le_encard_of_forall_fiber_ge [Finite M] {S : Set (M × N)}
    (hSfin : S.Finite) {k : ℕ} (hk : ∀ a : M, (k : ℕ∞) ≤ {y : N | (a, y) ∈ S}.encard) :
    (Set.univ : Set M).encard * (k : ℕ∞) ≤ S.encard := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let Sfin : Finset (M × N) := hSfin.toFinset
  have hScoe : (Sfin : Set (M × N)) = S := hSfin.coe_toFinset
  have hsum : Sfin.card = ∑ a : M, (Sfin.filter (fun p : M × N ↦ p.1 = a)).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hle_a : ∀ a : M, k ≤ (Sfin.filter (fun p : M × N ↦ p.1 = a)).card := fun a ↦ by
    have hka := hk a
    rw [← hScoe, encard_fiber_eq_filter_card, Nat.cast_le] at hka
    exact hka
  have hle_sum : Fintype.card M * k ≤ Sfin.card := by
    calc Fintype.card M * k = ∑ _ : M, k := by simp
      _ ≤ ∑ a : M, (Sfin.filter (fun p : M × N ↦ p.1 = a)).card :=
          Finset.sum_le_sum fun a _ ↦ hle_a a
      _ = Sfin.card := hsum.symm
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← hScoe, Set.encard_coe_eq_coe_finsetCard,
    ← Nat.cast_mul, Nat.cast_le]
  exact hle_sum

private lemma isRigidOver_comp_of_isRigid [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) {s : RigidityMode} (hrig : IsRigid L₂ N s)
    (S : Set (M × N)) :
    IsRigidOver (L₁.sum L₂) (M × N) s S ↔ IsRigidOver L₁ M s (Prod.fst '' S) := by
  rw [isRigidOver_comp_iff hE s S]
  exact and_iff_left fun a ↦ isRigidOver_of_isRigid hrig {y : N | (a, y) ∈ S}

/-- Unified existential rigidity degree of a composition `M[N]` when `N` is `s`-rigid. -/
theorem rigidityDeg_comp_existsQ_of_isRigid [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) (hrig : IsRigid L₂ N s) :
    rigidityDeg (L₁.sum L₂) (M × N) .existsQ s = rigidityDeg L₁ M .existsQ s := by
  refine le_antisymm ?_ ?_
  · nth_rw 2 [rigidityDeg_def]
    rw [le_sInf_iff]
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨A, hA, hArig⟩ := (isNRigid_existsQ s n).mp hn
    let y₀ : N := Classical.arbitrary N
    let f : M → M × N := fun x ↦ (x, y₀)
    have hfinj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
    have hfst : Prod.fst '' (f '' A) = A := by ext x; simp [f]
    refine rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s n).mpr
      ⟨f '' A, (hfinj.encard_image A).trans hA, ?_⟩)
    rw [isRigidOver_comp_of_isRigid hE hrig, hfst]
    exact hArig
  · nth_rw 2 [rigidityDeg_def]
    rw [le_sInf_iff]
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨S, hS, hSrig⟩ := (isNRigid_existsQ s n).mp hn
    have hArig : IsRigidOver L₁ M s (Prod.fst '' S) :=
      (isRigidOver_comp_of_isRigid hE hrig S).mp hSrig
    have hAfin : (Prod.fst '' S).Finite := (Set.finite_of_encard_eq_coe hS).image Prod.fst
    obtain ⟨m, hm⟩ := hAfin.exists_encard_eq_coe
    have hm_le : (m : ℕ∞) ≤ (n : ℕ∞) := by
      rw [← hm, ← hS]
      exact Set.encard_image_le Prod.fst S
    exact (rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s m).mpr
      ⟨Prod.fst '' S, hm, hArig⟩)).trans hm_le

/-- Unified existential rigidity degree of a composition `M[N]` when `N` is not `s`-rigid. -/
theorem rigidityDeg_comp_existsQ_of_not_isRigid [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) (hnot : ¬ IsRigid L₂ N s) :
    rigidityDeg (L₁.sum L₂) (M × N) .existsQ s =
      (Set.univ : Set M).encard * rigidityDeg L₂ N .existsQ s := by
  rcases isEmpty_or_nonempty M with hEmp | hNe
  · have h0 : rigidityDeg (L₁.sum L₂) (M × N) .existsQ s = 0 :=
      rigidityDeg_eq_zero_iff.mpr (isRigid_of_isEmpty s)
    have hu : (Set.univ : Set M) = ∅ := Set.eq_empty_of_isEmpty _
    rw [h0, hu, Set.encard_empty, zero_mul]
  have hN_ne0 : rigidityDeg L₂ N .existsQ s ≠ 0 := by
    rw [ne_eq, rigidityDeg_eq_zero_iff]
    exact hnot
  have hfiber_ne : ∀ {S : Set (M × N)}, IsRigidOver (L₁.sum L₂) (M × N) s S →
      ∀ a : M, {y : N | (a, y) ∈ S}.Nonempty := by
    intro S hSrig a
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hrig_empty : IsRigidOver L₂ N s ∅ :=
      hemp ▸ ((isRigidOver_comp_iff hE s S).mp hSrig).2 a
    exact hnot ((isRigid_iff s).mpr hrig_empty)
  by_cases hMfin : Finite M
  · by_cases hNtop : rigidityDeg L₂ N .existsQ s = ⊤
    · have hM_ne0 : (Set.univ : Set M).encard ≠ 0 :=
        Set.encard_ne_zero.mpr Set.univ_nonempty
      rw [hNtop, ENat.mul_top hM_ne0, rigidityDeg_eq_top_iff]
      intro n hn
      obtain ⟨S, hS, hSrig⟩ := (isNRigid_existsQ s n).mp hn
      let a₀ : M := Classical.arbitrary M
      have hSa_fin : {y : N | (a₀, y) ∈ S}.Finite :=
        (Set.finite_of_encard_eq_coe hS).preimage (Prod.mk_right_injective a₀).injOn
      obtain ⟨k, hk⟩ := hSa_fin.exists_encard_eq_coe
      have hle := rigidityDeg_le_of_isNRigid ((isNRigid_existsQ (L := L₂) (M := N) s k).mpr
        ⟨{y : N | (a₀, y) ∈ S}, hk, ((isRigidOver_comp_iff hE s S).mp hSrig).2 a₀⟩)
      rw [hNtop] at hle
      exact ENat.natCast_ne_top k (top_unique hle)
    · have hNlt : rigidityDeg L₂ N .existsQ s < ⊤ := lt_top_iff_ne_top.mpr hNtop
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hNlt.ne
      rw [← hd]
      obtain ⟨B, hBW⟩ := exists_witnessesRigidityDeg_of_lt_top hNlt
      obtain ⟨hBfin, hBrig, hBcard⟩ := witnessesRigidityDeg_iff.mp hBW
      have hBne : B.Nonempty := by
        rw [← Set.encard_pos, hBcard, ← hd]
        exact pos_iff_ne_zero.mpr (by simpa [← hd] using hN_ne0)
      let _ : Fintype M := Fintype.ofFinite M
      have hupper : rigidityDeg (L₁.sum L₂) (M × N) .existsQ s ≤
          (Set.univ : Set M).encard * (d : ℕ∞) := by
        let S : Set (M × N) := Set.univ ×ˢ B
        let Sfin : Finset (M × N) := (Finset.univ : Finset M) ×ˢ hBfin.toFinset
        have hScoe : (Sfin : Set (M × N)) = S := by ext ⟨a, y⟩; simp [S, Sfin]
        have hScard : S.encard = ((Fintype.card M * d : ℕ) : ℕ∞) := by
          have hBcoe : (hBfin.toFinset.card : ℕ∞) = (d : ℕ∞) := by
            rw [← hBfin.encard_eq_coe_toFinset_card, hBcard, ← hd]
          rw [← hScoe, Set.encard_coe_eq_coe_finsetCard, Finset.card_product,
            Finset.card_univ, Nat.cast_mul, hBcoe, ← Nat.cast_mul]
        have hSrig : IsRigidOver (L₁.sum L₂) (M × N) s S := by
          rw [isRigidOver_comp_iff hE s S]
          have hfst : Prod.fst '' S = Set.univ := by
            ext a; simp only [Set.mem_image, Set.mem_univ, iff_true, S, Set.mem_prod, true_and]
            obtain ⟨y, hy⟩ := hBne
            exact ⟨(a, y), hy, rfl⟩
          refine ⟨hfst ▸ isRigidOver_univ L₁ M s, fun a ↦ ?_⟩
          have hfib : {y : N | (a, y) ∈ S} = B := by ext y; simp [S]
          exact hfib ▸ hBrig
        have hle := rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s (Fintype.card M * d)).mpr
          ⟨S, hScard, hSrig⟩)
        simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_mul] using hle
      have hlower : (Set.univ : Set M).encard * (d : ℕ∞) ≤
          rigidityDeg (L₁.sum L₂) (M × N) .existsQ s := by
        rw [rigidityDeg_def, le_sInf_iff]
        rintro _ ⟨n, hn, rfl⟩
        obtain ⟨S, hS, hSrig⟩ := (isNRigid_existsQ s n).mp hn
        have hSfin : S.Finite := Set.finite_of_encard_eq_coe hS
        have hfib_ge : ∀ a : M, (d : ℕ∞) ≤ {y : N | (a, y) ∈ S}.encard := fun a ↦ by
          have hSa_fin : {y : N | (a, y) ∈ S}.Finite :=
            hSfin.preimage (Prod.mk_right_injective a).injOn
          obtain ⟨k, hk⟩ := hSa_fin.exists_encard_eq_coe
          have hdk := rigidityDeg_le_of_isNRigid ((isNRigid_existsQ (L := L₂) (M := N) s k).mpr
            ⟨{y : N | (a, y) ∈ S}, hk, ((isRigidOver_comp_iff hE s S).mp hSrig).2 a⟩)
          rw [← hd] at hdk
          exact hk ▸ hdk
        exact (mul_card_le_encard_of_forall_fiber_ge hSfin hfib_ge).trans hS.le
      exact le_antisymm hupper hlower
  · have hMinf : Infinite M := not_finite_iff_infinite.mp hMfin
    rw [Set.encard_univ, ENat.card_eq_top_of_infinite, ENat.top_mul hN_ne0,
      rigidityDeg_eq_top_iff]
    intro n hn
    obtain ⟨S, hS, hSrig⟩ := (isNRigid_existsQ s n).mp hn
    have hfst : Prod.fst '' S = Set.univ := by
      refine Set.eq_univ_of_forall fun a ↦ ?_
      obtain ⟨y, hy⟩ := hfiber_ne hSrig a
      exact ⟨(a, y), hy, rfl⟩
    have hfin_univ : (Set.univ : Set M).Finite :=
      hfst ▸ (Set.finite_of_encard_eq_coe hS).image Prod.fst
    exact hMfin (Set.finite_univ_iff.mp hfin_univ)

/-- Finiteness characterization of `degExists(M[N])` when `N` is `s`-rigid. -/
theorem rigidityDeg_comp_existsQ_lt_top_iff_of_isRigid [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) (hrig : IsRigid L₂ N s) :
    rigidityDeg (L₁.sum L₂) (M × N) .existsQ s < ⊤ ↔ rigidityDeg L₁ M .existsQ s < ⊤ := by
  rw [rigidityDeg_comp_existsQ_of_isRigid hE s hrig]

/-- Finiteness characterization of `degExists(M[N])` when `N` is not `s`-rigid. -/
theorem rigidityDeg_comp_existsQ_lt_top_iff_of_not_isRigid [Nonempty M] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) (hnot : ¬ IsRigid L₂ N s) :
    rigidityDeg (L₁.sum L₂) (M × N) .existsQ s < ⊤ ↔
      Finite M ∧ rigidityDeg L₂ N .existsQ s < ⊤ := by
  rw [rigidityDeg_comp_existsQ_of_not_isRigid hE s hnot, lt_top_iff_ne_top, lt_top_iff_ne_top]
  have hM_ne0 : (Set.univ : Set M).encard ≠ 0 := Set.encard_ne_zero.mpr Set.univ_nonempty
  have hN_ne0 : rigidityDeg L₂ N .existsQ s ≠ 0 := by
    rw [ne_eq, rigidityDeg_eq_zero_iff]
    exact hnot
  constructor
  · intro hne
    have hM_ne_top : (Set.univ : Set M).encard ≠ ⊤ := fun htop ↦
      hne (by rw [htop, ENat.top_mul hN_ne0])
    have hN_ne_top : rigidityDeg L₂ N .existsQ s ≠ ⊤ := fun htop ↦
      hne (by rw [htop, ENat.mul_top hM_ne0])
    exact ⟨Set.finite_univ_iff.mp (Set.encard_lt_top_iff.mp (lt_top_iff_ne_top.mpr hM_ne_top)),
      hN_ne_top⟩
  · rintro ⟨hMfin, hN_ne_top⟩
    let _ : Fintype M := Fintype.ofFinite M
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hN_ne_top
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← hd, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _

/-- Existential semantic degree of rigidity of an `$E$-definable` disjoint-language composition
`M[N]`. -/
theorem th_comp1 [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N) :
    (IsSemanticallyRigid L₂ N →
      degExistsSem (L₁.sum L₂) (M × N) = degExistsSem L₁ M) ∧
    (¬ IsSemanticallyRigid L₂ N →
      degExistsSem (L₁.sum L₂) (M × N) = (Set.univ : Set M).encard * degExistsSem L₂ N) := by
  refine ⟨fun hrig ↦ ?_, fun hnot ↦ ?_⟩
  · simpa [degExistsSem_eq] using rigidityDeg_comp_existsQ_of_isRigid hE .sem
      ((isRigid_iff .sem).mpr ((isRigidOver_sem ∅).mpr (isSemanticallyRigid_iff.mp hrig)))
  · refine ?_
    simpa [degExistsSem_eq] using rigidityDeg_comp_existsQ_of_not_isRigid hE .sem (fun hrig ↦
      hnot (isSemanticallyRigid_iff.mpr ((isRigidOver_sem ∅).mp ((isRigid_iff .sem).mp hrig))))

/-- Finiteness equivalence for the existential semantic rigidity degree of an `$E$-definable`
composition `M[N]` (without requiring `Finite N` when `N` is semantically rigid). -/
theorem th_comp1_lt_top_iff [Nonempty M] [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N) :
    (IsSemanticallyRigid L₂ N →
      (degExistsSem (L₁.sum L₂) (M × N) < ⊤ ↔ degExistsSem L₁ M < ⊤)) ∧
    (¬ IsSemanticallyRigid L₂ N →
      (degExistsSem (L₁.sum L₂) (M × N) < ⊤ ↔ Finite M ∧ degExistsSem L₂ N < ⊤)) := by
  refine ⟨fun hrig ↦ ?_, fun hnot ↦ ?_⟩
  · simpa [degExistsSem_eq] using rigidityDeg_comp_existsQ_lt_top_iff_of_isRigid hE .sem
      ((isRigid_iff .sem).mpr ((isRigidOver_sem ∅).mpr (isSemanticallyRigid_iff.mp hrig)))
  · simpa [degExistsSem_eq] using rigidityDeg_comp_existsQ_lt_top_iff_of_not_isRigid hE .sem
      (fun hrig ↦ hnot (isSemanticallyRigid_iff.mpr
        ((isRigidOver_sem ∅).mp ((isRigid_iff .sem).mp hrig))))

/-- Existential syntactic degree of rigidity of an `$E$-definable` disjoint-language composition
`M[N]`. -/
theorem th_comp2 [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N) :
    (IsSyntacticallyRigid L₂ N →
      degExistsSynt (L₁.sum L₂) (M × N) = degExistsSynt L₁ M) ∧
    (¬ IsSyntacticallyRigid L₂ N →
      degExistsSynt (L₁.sum L₂) (M × N) = (Set.univ : Set M).encard * degExistsSynt L₂ N) := by
  refine ⟨fun hrig ↦ ?_, fun hnot ↦ ?_⟩
  · simpa [degExistsSynt_eq] using rigidityDeg_comp_existsQ_of_isRigid hE .synt
      ((isRigid_iff .synt).mpr ((isRigidOver_synt ∅).mpr (isSyntacticallyRigid_iff.mp hrig)))
  · simpa [degExistsSynt_eq] using rigidityDeg_comp_existsQ_of_not_isRigid hE .synt (fun hrig ↦
      hnot (isSyntacticallyRigid_iff.mpr ((isRigidOver_synt ∅).mp ((isRigid_iff .synt).mp hrig))))

/-- Finiteness equivalence for the existential syntactic rigidity degree of an `$E$-definable`
composition `M[N]` (without requiring `Finite N` when `N` is syntactically rigid). -/
theorem th_comp2_lt_top_iff [Nonempty M] [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N) :
    (IsSyntacticallyRigid L₂ N →
      (degExistsSynt (L₁.sum L₂) (M × N) < ⊤ ↔ degExistsSynt L₁ M < ⊤)) ∧
    (¬ IsSyntacticallyRigid L₂ N →
      (degExistsSynt (L₁.sum L₂) (M × N) < ⊤ ↔ Finite M ∧ degExistsSynt L₂ N < ⊤)) := by
  refine ⟨fun hrig ↦ ?_, fun hnot ↦ ?_⟩
  · simpa [degExistsSynt_eq] using rigidityDeg_comp_existsQ_lt_top_iff_of_isRigid hE .synt
      ((isRigid_iff .synt).mpr ((isRigidOver_synt ∅).mpr (isSyntacticallyRigid_iff.mp hrig)))
  · simpa [degExistsSynt_eq] using rigidityDeg_comp_existsQ_lt_top_iff_of_not_isRigid hE .synt
      (fun hrig ↦ hnot (isSyntacticallyRigid_iff.mpr
        ((isRigidOver_synt ∅).mp ((isRigid_iff .synt).mp hrig))))

end ExistsDegrees

/-! ### 2. Errata Counterexamples for Theorems 5.3 and 5.4 -/

section ExistsCounterexamples

private lemma isEDefinableComposition_empty_fin2_nat_order :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    IsEDefinableComposition Language.empty Language.order (Fin 2) ℕ := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  rw [isEDefinableComposition_iff_exists_formula]
  let r : (Language.empty.sum Language.order).Relations 2 := Sum.inr Language.orderRel.le
  refine ⟨r.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⊔
    r.boundedFormula₂ (Term.var (Sum.inl 1)) (Term.var (Sum.inl 0)), fun p q ↦ ?_⟩
  rw [Formula.realize_sup]
  dsimp only [Formula.Realize]
  rw [BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₂]
  simp only [Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, r]
  have h01 (u v : Fin 2 × ℕ) : (∀ i j : Fin 2, (![u, v] i).1 = (![u, v] j).1) ↔ u.1 = v.1 := by
    refine ⟨fun h ↦ h 0 1, fun h i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [h]
  change ((∀ i j : Fin 2, (![p, q] i).1 = (![p, q] j).1) ∧
      ((fun i ↦ (![p, q] i).2) 0 ≤ (fun i ↦ (![p, q] i).2) 1)) ∨
    ((∀ i j : Fin 2, (![q, p] i).1 = (![q, p] j).1) ∧
      ((fun i ↦ (![q, p] i).2) 0 ≤ (fun i ↦ (![q, p] i).2) 1)) ↔ p.1 = q.1
  dsimp only
  rw [h01 p q, h01 q p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    eq_comm (a := q.1) (b := p.1), ← and_or_left]
  exact and_iff_left (le_total p.2 q.2)

/-- For `M = Fin 2` (`Language.empty`) and `N = (ℕ, ≤)` (`Language.order`), `M[N]` is
`$E$-definable` with `N` infinite and semantically rigid, yet `degExistsSem(M[N]) = 1 < ⊤`. -/
theorem th_comp1_infinite_rigid_counterexample :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    IsEDefinableComposition Language.empty Language.order (Fin 2) ℕ ∧
      IsRigid Language.order ℕ .sem ∧ Infinite ℕ ∧
      degExistsSem Language.empty (Fin 2) = 1 ∧
      degExistsSem (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 ∧
      degExistsSem (Language.empty.sum Language.order) (Fin 2 × ℕ) < ⊤ := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  have hE := isEDefinableComposition_empty_fin2_nat_order
  have hN_sem : IsSemanticallyRigid Language.order ℕ :=
    isSyntacticallyRigid_nat_order.isSemanticallyRigid
  have hN_rig : IsRigid Language.order ℕ .sem :=
    (isRigid_iff .sem).mpr ((isRigidOver_sem ∅).mpr (isSemanticallyRigid_iff.mp hN_sem))
  have hM_deg : degExistsSem Language.empty (Fin 2) = 1 := by
    have h4 := deg4_empty_of_finite (M := Fin 2)
    have hcard : Nat.card (Fin 2) - 1 = 1 := by simp
    rw [deg4_def] at h4
    simpa [hcard] using congrArg Prod.fst h4
  have hMN_deg : degExistsSem (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 :=
    ((th_comp1 hE).1 hN_sem).trans hM_deg
  exact ⟨hE, hN_rig, inferInstance, hM_deg, hMN_deg, hMN_deg ▸ (by decide : (1 : ℕ∞) < ⊤)⟩

/-- For `M = Fin 2` (`Language.empty`) and `N = (ℕ, ≤)` (`Language.order`), `M[N]` is
`$E$-definable` with `N` infinite and syntactically rigid, yet `degExistsSynt(M[N]) = 1 < ⊤`. -/
theorem th_comp2_infinite_rigid_counterexample :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    IsEDefinableComposition Language.empty Language.order (Fin 2) ℕ ∧
      IsRigid Language.order ℕ .synt ∧ Infinite ℕ ∧
      degExistsSynt Language.empty (Fin 2) = 1 ∧
      degExistsSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 ∧
      degExistsSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) < ⊤ := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  have hE := isEDefinableComposition_empty_fin2_nat_order
  have hN_synt : IsSyntacticallyRigid Language.order ℕ := isSyntacticallyRigid_nat_order
  have hN_rig : IsRigid Language.order ℕ .synt :=
    (isRigid_iff .synt).mpr ((isRigidOver_synt ∅).mpr (isSyntacticallyRigid_iff.mp hN_synt))
  have hM_deg : degExistsSynt Language.empty (Fin 2) = 1 := by
    have h4 := deg4_empty_of_finite (M := Fin 2)
    have hcard : Nat.card (Fin 2) - 1 = 1 := by simp
    rw [deg4_def] at h4
    simpa [hcard] using congrArg (fun x ↦ x.2.1) h4
  have hMN_deg : degExistsSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 :=
    ((th_comp2 hE).1 hN_synt).trans hM_deg
  exact ⟨hE, hN_rig, inferInstance, hM_deg, hMN_deg, hMN_deg ▸ (by decide : (1 : ℕ∞) < ⊤)⟩

end ExistsCounterexamples

/-! ### 3. Corollary 5.5 and Theorem 5.6: Universal Rigidity Degrees for Compositions -/

section ForallDegrees

universe u₁ v₁ u₂ v₂ w₁ w₂

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}
  [L₁.IsRelational] [L₂.IsRelational] [L₁.Structure M] [L₂.Structure N]

/-- An `$E$-definable` disjoint-language composition `M[N]` (with `M, N` nonempty) has
`∀`-rigidity degree `0` iff both `M` and `N` have `∀`-rigidity degree `0`. -/
theorem cor_zero [Nonempty M] [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (s : RigidityMode) :
    rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = 0 ↔
      rigidityDeg L₁ M .forallQ s = 0 ∧ rigidityDeg L₂ N .forallQ s = 0 := by
  simp only [rigidityDeg_eq_zero_iff, isRigid_iff]
  rw [isRigidOver_comp_iff hE s ∅]
  simp only [Set.image_empty, Set.mem_empty_iff_false, Set.ofPred_false]
  exact and_congr Iff.rfl ⟨fun h ↦ h (Classical.arbitrary M), fun h _ ↦ h⟩

private lemma rigidityDeg_fst_le_comp_forallQ [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) :
    rigidityDeg L₁ M .forallQ s ≤ rigidityDeg (L₁.sum L₂) (M × N) .forallQ s := by
  nth_rw 2 [rigidityDeg_def]
  rw [le_sInf_iff]
  rintro _ ⟨k, hk, rfl⟩
  refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ s k).mpr fun A hA ↦ ?_)
  let y₀ : N := Classical.arbitrary N
  let f : M → M × N := fun x ↦ (x, y₀)
  have hfinj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have hfst : Prod.fst '' (f '' A) = A := by ext x; simp [f]
  have hSrig := (isNRigid_forallQ s k).mp hk (f '' A) ((hfinj.encard_image A).trans hA)
  exact hfst ▸ ((isRigidOver_comp_iff hE s (f '' A)).mp hSrig).1

private lemma encard_prod_univ_right [Finite N] {B : Set M} {b : ℕ} (hB : B.encard = b) :
    (B ×ˢ (Set.univ : Set N)).encard = ((b * Nat.card N : ℕ) : ℕ∞) := by
  let _ : Fintype N := Fintype.ofFinite N
  have hBfin : B.Finite := Set.finite_of_encard_eq_coe hB
  let Tfin : Finset (M × N) := hBfin.toFinset ×ˢ (Finset.univ : Finset N)
  have hTcoe : (Tfin : Set (M × N)) = B ×ˢ (Set.univ : Set N) := by
    ext ⟨a, y⟩; simp [Tfin]
  have hBc : hBfin.toFinset.card = b := by
    rw [← Nat.cast_inj (R := ℕ∞), ← hBfin.encard_eq_coe_toFinset_card, hB]
  rw [← hTcoe, Set.encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_univ, hBc,
    Nat.card_eq_fintype_card]

private lemma sum_fiber_le_image_mul [Finite N] {S : Set (M × N)} (hSfin : S.Finite) :
    S.encard ≤ (Prod.fst '' S).encard * (Nat.card N : ℕ∞) := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let Sfin : Finset (M × N) := hSfin.toFinset
  have hScoe : (Sfin : Set (M × N)) = S := hSfin.coe_toFinset
  have hAfin : (Prod.fst '' S).Finite := hSfin.image Prod.fst
  let Afin : Finset M := hAfin.toFinset
  have hAcoe : (Afin : Set M) = Prod.fst '' S := hAfin.coe_toFinset
  have hsum : Sfin.card = ∑ a ∈ Afin, (Sfin.filter (fun p : M × N ↦ p.1 = a)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Sfin) (t := Afin) fun p hp ↦ by
      rw [hAcoe]
      exact ⟨p, hScoe ▸ hp, rfl⟩
  have hle_a : ∀ a ∈ Afin, (Sfin.filter (fun p : M × N ↦ p.1 = a)).card ≤ Fintype.card N :=
    fun a _ ↦ by
      have hinj : Set.InjOn Prod.snd (Sfin.filter (fun p : M × N ↦ p.1 = a) : Set (M × N)) :=
        fun p hp q hq hpq ↦ by
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
          exact Prod.ext (hp.2.trans hq.2.symm) hpq
      simpa [Finset.card_univ] using Finset.card_le_card_of_injOn Prod.snd
        (fun _ _ ↦ Finset.mem_univ _) hinj
  have hle_sum : Sfin.card ≤ Afin.card * Fintype.card N := by
    rw [hsum]
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hle_a
  rw [← hAcoe, ← hScoe, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
    Nat.card_eq_fintype_card, ← Nat.cast_mul, Nat.cast_le]
  exact hle_sum

/-- Exact value of `degForall(M[N])` when `N` is finite with `degForall(N) = 0` and
`degForall(M) = m ≥ 1`. -/
theorem th_comp3_eq_a [Nonempty N] [Finite N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : rigidityDeg L₁ M .forallQ s = m) (hn : rigidityDeg L₂ N .forallQ s = 0) :
    rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = (((m - 1) * Nat.card N + 1 : ℕ) : ℕ∞) := by
  have hNrig : IsRigid L₂ N s := rigidityDeg_eq_zero_iff.mp hn
  have hMnr : IsNRigid L₁ M .forallQ s m := isNRigid_of_rigidityDeg_eq_nat hm
  obtain ⟨B, hB, hBnot⟩ := (rigidityDeg_forallQ_eq_nat_iff s m).mp hm |>.2 (m - 1) (by omega)
  let k : ℕ := (m - 1) * Nat.card N + 1
  rw [rigidityDeg_forallQ_eq_nat_iff]
  refine ⟨(isNRigid_forallQ s k).mpr fun S hS ↦ ?_, fun j hj ↦ ?_⟩
  · have hSfin : S.Finite := Set.finite_of_encard_eq_coe hS
    have hAm : (m : ℕ∞) ≤ (Prod.fst '' S).encard := by
      have hAfin : (Prod.fst '' S).Finite := hSfin.image Prod.fst
      obtain ⟨a, ha⟩ := hAfin.exists_encard_eq_coe
      have hle := sum_fiber_le_image_mul hSfin
      rw [hS, ha, ← Nat.cast_mul, Nat.cast_le] at hle
      have hNpos : 0 < Nat.card N := Nat.card_pos
      have hma : m ≤ a := by
        by_contra! hlt
        have h1 : a ≤ m - 1 := by omega
        have h2 : a * Nat.card N ≤ (m - 1) * Nat.card N := Nat.mul_le_mul_right _ h1
        dsimp only [k] at hle
        omega
      exact ha ▸ Nat.cast_le.mpr hma
    obtain ⟨A, hAS, hA⟩ := Set.exists_subset_encard_eq hAm
    have hArig : IsRigidOver L₁ M s A := (isNRigid_forallQ s m).mp hMnr A hA
    rw [isRigidOver_comp_of_isRigid hE hNrig]
    exact hArig.mono hAS
  · let T : Set (M × N) := B ×ˢ Set.univ
    have hTcard : T.encard = ((k - 1 : ℕ) : ℕ∞) := by
      simpa [T, k] using encard_prod_univ_right (N := N) hB
    have hj_le : (j : ℕ∞) ≤ T.encard := hTcard ▸ Nat.cast_le.mpr (by omega)
    obtain ⟨S, hST, hS⟩ := Set.exists_subset_encard_eq hj_le
    refine ⟨S, hS, fun hSrig ↦ hBnot ?_⟩
    have hfst : Prod.fst '' S ⊆ B := fun a ⟨p, hpS, hpa⟩ ↦ hpa ▸ (hST hpS).1
    exact ((isRigidOver_comp_of_isRigid hE hNrig S).mp hSrig).mono hfst

/-- Exact value of `degForall(M[N])` when `M` and `N` are finite and `0 < degForall(N)`. -/
theorem th_comp3_eq_b [Nonempty M] [Nonempty N] [Finite M] [Finite N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode)
    (hn_pos : 0 < rigidityDeg L₂ N .forallQ s) :
    rigidityDeg (L₁.sum L₂) (M × N) .forallQ s =
      (((Nat.card M - 1) * Nat.card N : ℕ) : ℕ∞) + rigidityDeg L₂ N .forallQ s := by
  have hN_lt : rigidityDeg L₂ N .forallQ s < ⊤ :=
    (rigidityDeg_le_card_sub_one .forallQ s).trans_lt (ENat.natCast_lt_top _)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hN_lt.ne
  have hd_pos : 1 ≤ d := by
    rw [← hd] at hn_pos
    exact Nat.cast_lt.mp hn_pos
  have hNnr : IsNRigid L₂ N .forallQ s d := isNRigid_of_rigidityDeg_eq_nat hd.symm
  obtain ⟨B, hB, hBnot⟩ := (rigidityDeg_forallQ_eq_nat_iff s d).mp hd.symm |>.2 (d - 1) (by omega)
  let k : ℕ := (Nat.card M - 1) * Nat.card N + d
  rw [← hd, ← Nat.cast_add, rigidityDeg_forallQ_eq_nat_iff]
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype N := Fintype.ofFinite N
  have hMpos : 1 ≤ Nat.card M := Nat.card_pos
  have hNpos : 1 ≤ Nat.card N := Nat.card_pos
  have hle_d : d ≤ Nat.card N - 1 :=
    Nat.cast_le.mp (hd.symm ▸ rigidityDeg_le_card_sub_one (L := L₂) (M := N) .forallQ s)
  have hMNcard : Nat.card (M × N) = Nat.card M * Nat.card N := Nat.card_prod M N
  refine ⟨(isNRigid_forallQ s k).mpr fun S hS ↦ ?_, fun j hj ↦ ?_⟩
  · have hScompl : Sᶜ.encard = ((Nat.card N - d : ℕ) : ℕ∞) := by
      have hsum : S.encard + Sᶜ.encard = ((Nat.card M * Nat.card N : ℕ) : ℕ∞) := by
        simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card,
          Finset.card_product] using Set.encard_add_encard_compl S
      have hdk : k + (Nat.card N - d) = Nat.card M * Nat.card N := by
        have hle_prod : Nat.card N ≤ Nat.card M * Nat.card N :=
          Nat.le_mul_of_pos_left _ hMpos
        dsimp only [k]
        rw [Nat.sub_mul, one_mul]
        omega
      rw [hS] at hsum
      have hsum' : (k : ℕ∞) + Sᶜ.encard = (k : ℕ∞) + ((Nat.card N - d : ℕ) : ℕ∞) := by
        rw [hsum, ← hdk, Nat.cast_add]
      exact WithTop.add_left_cancel (ENat.natCast_ne_top k) hsum'
    have hfib_ge : ∀ a : M, (d : ℕ∞) ≤ {y : N | (a, y) ∈ S}.encard := fun a ↦ by
      let S_a : Set N := {y : N | (a, y) ∈ S}
      have hcompl_le : S_aᶜ.encard ≤ Sᶜ.encard := by
        have hinj : Function.Injective (Prod.mk a : N → M × N) := Prod.mk_right_injective a
        rw [← hinj.encard_image S_aᶜ]
        exact Set.encard_le_encard fun p ⟨y, hy, hpy⟩ ↦ hpy ▸ hy
      have hSa_sum : S_a.encard + S_aᶜ.encard = (Nat.card N : ℕ∞) := by
        simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card] using
          Set.encard_add_encard_compl S_a
      have hSa_compl_le : S_aᶜ.encard ≤ ((Nat.card N - d : ℕ) : ℕ∞) := hScompl ▸ hcompl_le
      obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp
        (lt_of_le_of_lt hSa_compl_le (ENat.natCast_lt_top _)).ne
      have hSa_fin : S_a.Finite := Set.toFinite S_a
      obtain ⟨s_a, hsa⟩ := hSa_fin.exists_encard_eq_coe
      rw [hsa, ← hc, ← Nat.cast_add, Nat.cast_inj] at hSa_sum
      have hc_le : c ≤ Nat.card N - d := Nat.cast_le.mp (hc ▸ hSa_compl_le)
      rw [hsa, Nat.cast_le]
      omega
    have hfib_rig : ∀ a : M, IsRigidOver L₂ N s {y : N | (a, y) ∈ S} := fun a ↦ by
      obtain ⟨C, hCS, hC⟩ := Set.exists_subset_encard_eq (hfib_ge a)
      exact ((isNRigid_forallQ s d).mp hNnr C hC).mono hCS
    have hfst : Prod.fst '' S = Set.univ := by
      refine Set.eq_univ_of_forall fun a ↦ ?_
      have hne : {y : N | (a, y) ∈ S}.Nonempty := by
        rw [← Set.encard_pos]
        exact lt_of_lt_of_le (by exact_mod_cast hd_pos) (hfib_ge a)
      obtain ⟨y, hy⟩ := hne
      exact ⟨(a, y), hy, rfl⟩
    rw [isRigidOver_comp_iff hE s S]
    exact ⟨hfst ▸ isRigidOver_univ L₁ M s, hfib_rig⟩
  · let a₀ : M := Classical.arbitrary M
    let A : Set M := ({a₀} : Set M)ᶜ
    have hAcard : A.encard = ((Nat.card M - 1 : ℕ) : ℕ∞) := by
      have hsum : ({a₀} : Set M).encard + A.encard = (Nat.card M : ℕ∞) := by
        simpa [A, Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card] using
          Set.encard_add_encard_compl ({a₀} : Set M)
      have hsum' : (1 : ℕ∞) + A.encard = (Nat.card M : ℕ∞) := by
        simpa [Set.encard_singleton] using hsum
      have h1 : (1 : ℕ∞) + A.encard = (1 : ℕ∞) + ((Nat.card M - 1 : ℕ) : ℕ∞) := by
        rw [hsum', ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hMpos]
      exact WithTop.add_left_cancel (ENat.natCast_ne_top 1) h1
    let T₁ : Set (M × N) := A ×ˢ Set.univ
    let T₂ : Set (M × N) := {a₀} ×ˢ B
    let T : Set (M × N) := T₁ ∪ T₂
    have hdisj : Disjoint T₁ T₂ := Set.disjoint_left.mpr fun ⟨a, y⟩ ⟨haA, _⟩ ⟨ha0, _⟩ ↦
      haA ha0
    have hT₁_card : T₁.encard = (((Nat.card M - 1) * Nat.card N : ℕ) : ℕ∞) :=
      encard_prod_univ_right hAcard
    have hT₂_card : T₂.encard = ((d - 1 : ℕ) : ℕ∞) := by
      have hinj : Function.Injective (Prod.mk a₀ : N → M × N) := Prod.mk_right_injective a₀
      have himg : Prod.mk a₀ '' B = T₂ := by ext ⟨a, y⟩; simp [T₂, eq_comm, and_comm]
      rw [← himg, hinj.encard_image, hB]
    have hTcard : T.encard = ((k - 1 : ℕ) : ℕ∞) := by
      have hsum := Set.encard_union_eq hdisj
      change (T₁ ∪ T₂).encard = T₁.encard + T₂.encard at hsum
      rw [hT₁_card, hT₂_card, ← Nat.cast_add] at hsum
      rw [hsum]
      congr 1; dsimp only [k]; omega
    have hj_le : (j : ℕ∞) ≤ T.encard := hTcard ▸ Nat.cast_le.mpr (by omega)
    obtain ⟨S, hST, hS⟩ := Set.exists_subset_encard_eq hj_le
    refine ⟨S, hS, fun hSrig ↦ hBnot ?_⟩
    have hfib : {y : N | (a₀, y) ∈ S} ⊆ B := fun y hy ↦ by
      rcases hST hy with ⟨haA, _⟩ | ⟨_, hyB⟩
      · exact (haA rfl).elim
      · exact hyB
    exact (((isRigidOver_comp_iff hE s S).mp hSrig).2 a₀).mono hfib

/-- Universal rigidity degree `degForall(M[N]) = 1` whenever `degForall(M) = 1` and
`degForall(N) = 0`. -/
theorem th_comp3_eq_c [Nonempty M] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode)
    (hm : rigidityDeg L₁ M .forallQ s = 1) (hn : rigidityDeg L₂ N .forallQ s = 0) :
    rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = 1 := by
  have hNrig : IsRigid L₂ N s := rigidityDeg_eq_zero_iff.mp hn
  have hMnr : IsNRigid L₁ M .forallQ s 1 := isNRigid_of_rigidityDeg_eq_nat (by simpa using hm)
  have hpos : 0 < rigidityDeg (L₁.sum L₂) (M × N) .forallQ s := by
    by_contra! hle
    have h0 : rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = 0 := le_zero_iff.mp hle
    have hm0 := ((cor_zero hE s).mp h0).1
    rw [hm] at hm0
    exact one_ne_zero hm0
  have hle1 : rigidityDeg (L₁.sum L₂) (M × N) .forallQ s ≤ 1 := by
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ s 1).mpr fun S hS ↦ ?_)
    obtain ⟨p, rfl⟩ := Set.encard_eq_one.mp hS
    rw [isRigidOver_comp_of_isRigid hE hNrig]
    simpa using (isNRigid_forallQ s 1).mp hMnr {p.1} (Set.encard_singleton p.1)
  exact le_antisymm hle1 (Order.one_le_iff_pos.mpr hpos)

/-- Universal rigidity degree `degForall(M[N]) = degForall(N)` whenever `M` is a singleton
(`Subsingleton M` and `Nonempty M`). -/
theorem th_comp3_eq_d [Nonempty M] [Nonempty N] [Subsingleton M]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) :
    rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = rigidityDeg L₂ N .forallQ s := by
  have hnr_iff (n : ℕ) :
      IsNRigid (L₁.sum L₂) (M × N) .forallQ s n ↔ IsNRigid L₂ N .forallQ s n := by
    simp only [isNRigid_forallQ]
    constructor
    · intro h B hB
      let a₀ : M := Classical.arbitrary M
      let f : N → M × N := Prod.mk a₀
      have hfinj : Function.Injective f := Prod.mk_right_injective a₀
      have hSrig := h (f '' B) ((hfinj.encard_image B).trans hB)
      have hfib : {y : N | (a₀, y) ∈ f '' B} = B := by ext y; simp [f]
      exact hfib ▸ ((isRigidOver_comp_iff hE s (f '' B)).mp hSrig).2 a₀
    · intro h S hS
      have hginj : Set.InjOn Prod.snd S := fun p _ q _ hpq ↦
        Prod.ext (Subsingleton.elim p.1 q.1) hpq
      have hBcard : (Prod.snd '' S).encard = (n : ℕ∞) := hginj.encard_image.trans hS
      have hBrig := h (Prod.snd '' S) hBcard
      rw [isRigidOver_comp_iff hE s S]
      refine ⟨isRigidOver_subsingleton s (Prod.fst '' S), fun a ↦ ?_⟩
      have hfib : {y : N | (a, y) ∈ S} = Prod.snd '' S := by
        ext y
        refine ⟨fun hy ↦ ⟨(a, y), hy, rfl⟩, fun ⟨⟨a', y'⟩, hp, hy⟩ ↦ ?_⟩
        rw [Subsingleton.elim a a', ← hy]
        exact hp
      exact hfib ▸ hBrig
  simp only [rigidityDeg_def, hnr_iff]

/-- Repaired characterization of `degForall(M[N]) < ⊤` when `0 < degForall(M[N])` (omitting the
unneeded `Infinite M` hypothesis when `degForall(M) = 1` and `degForall(N) = 0`). -/
theorem th_comp3_lt_top_iff [Nonempty M] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode)
    (hpos : 0 < rigidityDeg (L₁.sum L₂) (M × N) .forallQ s) :
    rigidityDeg (L₁.sum L₂) (M × N) .forallQ s < ⊤ ↔
      (Finite M ∧ Finite N) ∨
      (rigidityDeg L₁ M .forallQ s = 1 ∧ rigidityDeg L₂ N .forallQ s = 0) ∨
      (Infinite M ∧ Finite N ∧ 2 ≤ rigidityDeg L₁ M .forallQ s ∧
        rigidityDeg L₁ M .forallQ s < ⊤ ∧ rigidityDeg L₂ N .forallQ s = 0) ∨
      (Subsingleton M ∧ Infinite N ∧ 0 < rigidityDeg L₂ N .forallQ s ∧
        rigidityDeg L₂ N .forallQ s < ⊤) := by
  constructor
  · intro hlt
    by_cases hNfin : Finite N
    · by_cases hMfin : Finite M
      · exact Or.inl ⟨hMfin, hNfin⟩
      · have hMinf : Infinite M := not_finite_iff_infinite.mp hMfin
        have hN0 : rigidityDeg L₂ N .forallQ s = 0 := by
          by_contra hNne0
          have hNnot : ¬ IsRigid L₂ N s := fun hr ↦ hNne0 (rigidityDeg_eq_zero_iff.mpr hr)
          have hEx_top : rigidityDeg (L₁.sum L₂) (M × N) .existsQ s = ⊤ := by
            rw [rigidityDeg_comp_existsQ_of_not_isRigid hE s hNnot, Set.encard_univ,
              ENat.card_eq_top_of_infinite, ENat.top_mul (fun h ↦
              hNnot (rigidityDeg_eq_zero_iff.mp h))]
          have htop : rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = ⊤ :=
            top_unique (hEx_top ▸ existsQ_le_forallQ (L₁.sum L₂) (M × N) s)
          exact hlt.ne htop
        have hM_lt : rigidityDeg L₁ M .forallQ s < ⊤ :=
          lt_of_le_of_lt (rigidityDeg_fst_le_comp_forallQ hE s) hlt
        have hM_ne0 : rigidityDeg L₁ M .forallQ s ≠ 0 := fun hM0 ↦
          hpos.ne' ((cor_zero hE s).mpr ⟨hM0, hN0⟩)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hM_lt.ne
        have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun hm0 ↦ by
          rw [hm0, Nat.cast_zero] at hm; exact hM_ne0 hm.symm)
        rcases eq_or_lt_of_le hm_pos with rfl | hm2
        · exact Or.inr (Or.inl ⟨by simpa using hm.symm, hN0⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨hMinf, hNfin, ?_, hM_lt, hN0⟩))
          rw [← hm]
          exact_mod_cast hm2
    · have hNinf : Infinite N := not_finite_iff_infinite.mp hNfin
      by_cases hN0 : rigidityDeg L₂ N .forallQ s = 0
      · have hM_ne0 : rigidityDeg L₁ M .forallQ s ≠ 0 := fun hM0 ↦
          hpos.ne' ((cor_zero hE s).mpr ⟨hM0, hN0⟩)
        have hM_lt2 : rigidityDeg L₁ M .forallQ s < 2 := by
          by_contra! hge2
          have hnot1 : ¬ IsNRigid L₁ M .forallQ s 1 := fun h1 ↦
            not_lt_of_ge (rigidityDeg_le_of_isNRigid h1)
              (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hge2)
          rw [isNRigid_forallQ] at hnot1
          push Not at hnot1
          obtain ⟨A₀, hA₀, hA₀not⟩ := hnot1
          obtain ⟨a₀, rfl⟩ := Set.encard_eq_one.mp hA₀
          have htop : rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = ⊤ := by
            rw [rigidityDeg_eq_top_iff]
            intro k hk
            have hfib_inf : ({a₀} ×ˢ (Set.univ : Set N)).Infinite := by
              refine Set.infinite_of_injective_forall_mem (Prod.mk_right_injective a₀)
                fun y ↦ ⟨rfl, Set.mem_univ y⟩
            have hk_le : (k : ℕ∞) ≤ ({a₀} ×ˢ (Set.univ : Set N)).encard := by
              rw [hfib_inf.encard_eq]; exact le_top
            obtain ⟨S, hSsub, hS⟩ := Set.exists_subset_encard_eq hk_le
            have hSrig := (isNRigid_forallQ s k).mp hk S hS
            have hfst : Prod.fst '' S ⊆ {a₀} := fun a ⟨p, hpS, hpa⟩ ↦ hpa ▸ (hSsub hpS).1
            exact hA₀not (((isRigidOver_comp_iff hE s S).mp hSrig).1.mono hfst)
          exact hlt.ne htop
        have hM1 : rigidityDeg L₁ M .forallQ s = 1 := by
          obtain ⟨m, hm⟩ :=
            ENat.ne_top_iff_exists.mp (lt_trans hM_lt2 (by decide : (2 : ℕ∞) < ⊤)).ne
          have hm_lt2 : m < 2 := Nat.cast_lt.mp (hm ▸ hM_lt2)
          have hm_ne0 : m ≠ 0 := fun hm0 ↦ by rw [hm0, Nat.cast_zero] at hm; exact hM_ne0 hm.symm
          have : m = 1 := by omega
          simpa [this] using hm.symm
        exact Or.inr (Or.inl ⟨hM1, hN0⟩)
      · have hNpos : 0 < rigidityDeg L₂ N .forallQ s := pos_iff_ne_zero.mpr hN0
        have hNnot : ¬ IsRigid L₂ N s := fun hr ↦ hN0 (rigidityDeg_eq_zero_iff.mpr hr)
        have hMsub : Subsingleton M := by
          by_contra hnot_sub
          rw [not_subsingleton_iff_nontrivial] at hnot_sub
          obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne M
          have htop : rigidityDeg (L₁.sum L₂) (M × N) .forallQ s = ⊤ := by
            rw [rigidityDeg_eq_top_iff]
            intro k hk
            have hfib_inf : ({a₀} ×ˢ (Set.univ : Set N)).Infinite := by
              refine Set.infinite_of_injective_forall_mem (Prod.mk_right_injective a₀)
                fun y ↦ ⟨rfl, Set.mem_univ y⟩
            have hk_le : (k : ℕ∞) ≤ ({a₀} ×ˢ (Set.univ : Set N)).encard := by
              rw [hfib_inf.encard_eq]; exact le_top
            obtain ⟨S, hSsub, hS⟩ := Set.exists_subset_encard_eq hk_le
            have hSrig := (isNRigid_forallQ s k).mp hk S hS
            have hemp : {y : N | (a₁, y) ∈ S} = ∅ := by
              ext y
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hy
              exact hne ((hSsub hy).1 : a₁ = a₀).symm
            have hrig_empty : IsRigid L₂ N s :=
              (isRigid_iff s).mpr (hemp ▸ ((isRigidOver_comp_iff hE s S).mp hSrig).2 a₁)
            exact hNnot hrig_empty
          exact hlt.ne htop
        have hNlt : rigidityDeg L₂ N .forallQ s < ⊤ :=
          (th_comp3_eq_d hE s) ▸ hlt
        exact Or.inr (Or.inr (Or.inr ⟨hMsub, hNinf, hNpos, hNlt⟩))
  · rintro (⟨hMfin, hNfin⟩ | ⟨hM1, hN0⟩ | ⟨_, hNfin, hM2, hMlt, hN0⟩ | ⟨hMsub, _, _, hNlt⟩)
    · exact (rigidityDeg_le_card_sub_one .forallQ s).trans_lt (ENat.natCast_lt_top _)
    · rw [th_comp3_eq_c hE s hM1 hN0]
      exact by decide
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hMlt.ne
      have hm2 : 2 ≤ m := Nat.cast_le.mp (hm ▸ hM2)
      rw [th_comp3_eq_a hE s (by omega) hm.symm hN0]
      exact ENat.natCast_lt_top _
    · rw [th_comp3_eq_d hE s]
      exact hNlt

/-- For `M = Fin 2` (`Language.empty`) and `N = (ℕ, ≤)` (`Language.order`), `M[N]` is
`$E$-definable` with `0 < degForallSem = 1 < ⊤` and `0 < degForallSynt = 1 < ⊤`, while all four
printed finiteness disjuncts fail because `M` is finite. -/
theorem th_comp3_finiteM_infiniteN_counterexample :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    IsEDefinableComposition Language.empty Language.order (Fin 2) ℕ ∧
      0 < degForallSem (Language.empty.sum Language.order) (Fin 2 × ℕ) ∧
      degForallSem (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 ∧
      degForallSem (Language.empty.sum Language.order) (Fin 2 × ℕ) < ⊤ ∧
      0 < degForallSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) ∧
      degForallSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 ∧
      degForallSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) < ⊤ ∧
      ∀ s : RigidityMode,
        ¬ ((Finite (Fin 2) ∧ Finite ℕ) ∨
          (Infinite (Fin 2) ∧ rigidityDeg Language.empty (Fin 2) .forallQ s = 1 ∧
            rigidityDeg Language.order ℕ .forallQ s = 0) ∨
          (Infinite (Fin 2) ∧ Finite ℕ ∧
            2 ≤ rigidityDeg Language.empty (Fin 2) .forallQ s ∧
            rigidityDeg Language.empty (Fin 2) .forallQ s < ⊤ ∧
            rigidityDeg Language.order ℕ .forallQ s = 0) ∨
          (Subsingleton (Fin 2) ∧ Infinite ℕ ∧
            0 < rigidityDeg Language.order ℕ .forallQ s ∧
            rigidityDeg Language.order ℕ .forallQ s < ⊤)) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  have hE := isEDefinableComposition_empty_fin2_nat_order
  have hM4 := deg4_empty_of_finite (M := Fin 2)
  have hN4 := deg4_nat_order
  have hcard : Nat.card (Fin 2) - 1 = 1 := by simp
  rw [deg4_def, hcard] at hM4
  rw [deg4_def] at hN4
  have hMsem : degForallSem Language.empty (Fin 2) = 1 := by
    simpa using congrArg (fun x ↦ x.2.2.1) hM4
  have hMsynt : degForallSynt Language.empty (Fin 2) = 1 := by
    simpa using congrArg (fun x ↦ x.2.2.2) hM4
  have hNsem : degForallSem Language.order ℕ = 0 := congrArg (fun x ↦ x.2.2.1) hN4
  have hNsynt : degForallSynt Language.order ℕ = 0 := congrArg (fun x ↦ x.2.2.2) hN4
  have hMNsem : degForallSem (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 := by
    rw [degForallSem_eq]
    exact th_comp3_eq_c hE .sem (by simpa [degForallSem_eq] using hMsem)
      (by simpa [degForallSem_eq] using hNsem)
  have hMNsynt : degForallSynt (Language.empty.sum Language.order) (Fin 2 × ℕ) = 1 := by
    rw [degForallSynt_eq]
    exact th_comp3_eq_c hE .synt (by simpa [degForallSynt_eq] using hMsynt)
      (by simpa [degForallSynt_eq] using hNsynt)
  refine ⟨hE, hMNsem ▸ by decide, hMNsem, hMNsem ▸ by decide,
    hMNsynt ▸ by decide, hMNsynt, hMNsynt ▸ by decide, fun s hdisj ↦ ?_⟩
  rcases hdisj with ⟨_, hNfin⟩ | ⟨hMinf, _⟩ | ⟨hMinf, _⟩ | ⟨hMsub, _⟩
  · exact not_finite_iff_infinite.mpr inferInstance hNfin
  · exact not_infinite_iff_finite.mpr inferInstance hMinf
  · exact not_infinite_iff_finite.mpr inferInstance hMinf
  · exact absurd (hMsub.elim 0 1) (by decide)

end ForallDegrees

end Papers.arxiv_2307_13228
