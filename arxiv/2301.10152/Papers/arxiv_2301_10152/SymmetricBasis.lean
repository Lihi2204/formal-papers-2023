module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "How Jellyfish
   Characterise Alternating Group Equivariant Neural Networks", arXiv:2301.10152 (v1),
   https://arxiv.org/abs/2301.10152. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2301_10152.TensorAction

/-!
# Set Partitions and the Standard Basis of $\mathrm{Hom}_{S_n}(V^{\otimes k}, V^{\otimes l})$

This module formalizes Section 5 of Pearce-Crump, *How Jellyfish Characterise Alternating Group
Equivariant Neural Networks* (`arXiv:2301.10152v1`) for $V = \mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2301_10152.SetPartition`, `Papers.arxiv_2301_10152.RestrictedSetPartition`:
  set partitions $\Pi_{l+k}$ of $[l+k]$ and $n$-restricted set partitions $\Pi_{l+k, n}$ having
  at most $n$ blocks.
* `Papers.arxiv_2301_10152.restrictedBellNumber`,
  `Papers.arxiv_2301_10152.card_restrictedSetPartition`: enumeration of $\Pi_{m, n}$ via
  Stirling numbers of the second kind.
* `Papers.arxiv_2301_10152.concatTuple`, `Papers.arxiv_2301_10152.leftTuple`,
  `Papers.arxiv_2301_10152.rightTuple`: concatenation $(I, J) \in [n]^{l+k}$ of $I \in [n]^l$
  and $J \in [n]^k$.
* `Papers.arxiv_2301_10152.fiberSetPartition`, `Papers.arxiv_2301_10152.canonicalTuple`:
  the bijection between $S_n$-orbits on $[n]^{l+k}$ and $\Pi_{l+k, n}$ via canonical block
  labelling $(I_\pi, J_\pi)$.
* `Papers.arxiv_2301_10152.snBasisMatrix`, `Papers.arxiv_2301_10152.snBasisIntertwiner`,
  `Papers.arxiv_2301_10152.snIntertwiningBasis`,
  `Papers.arxiv_2301_10152.finrank_snIntertwiningMap`: the orbit-sum basis
  $\{X_\pi \mid \pi \in \Pi_{l+k, n}\}$ of
  $\mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$ and its
  dimension formula $\Bell(l+k, n)$.

## Source correspondence

Source file: `jellyfish.tex` (`arXiv:2301.10152v1`):
* Section 5.1: `SetPartition`, `RestrictedSetPartition`,
  `restrictedBellNumber`, `card_restrictedSetPartition`, `card_restrictedSetPartition_pos`.
* Section 5.2: `concatTuple`, `leftTuple`,
  `rightTuple`, `fiberSetPartition`, `fiberRestrictedSetPartition`, `canonicalTuple`, `snOrbit`,
  `mem_snOrbit_canonicalTuple_iff`, `snBasisMatrix`, `snBasisIntertwiner`,
  `snIntertwiningBasis`, `finrank_snIntertwiningMap`.

## Formalization Notes

* Equation (4) (Section 5.1) writes
  $\Bell(l+k, n) = \sum_{t=1}^{n} \genfrac{\{}{\}}{0pt}{}{l+k}{t}$; when $l = k = 0$, the empty
  partition in $\Pi_{0, n}$ has $t = 0$ blocks, so the full count is
  $\sum_{t=0}^{n} \genfrac{\{}{\}}{0pt}{}{l+k}{t}$ (`restrictedBellNumber`), which agrees with
  $\sum_{t=1}^{n} \genfrac{\{}{\}}{0pt}{}{l+k}{t}$ whenever $1 \le l + k$
  (`card_restrictedSetPartition_pos`).
-/

@[expose] public section

open scoped Finset TensorProduct

namespace Papers.arxiv_2301_10152

/-! ### Set partitions $\Pi_m$ and $n$-restricted set partitions $\Pi_{m, n}$ -/

/-- A set partition of $[m] = \mathrm{Fin}\, m$ ($\Pi_m$). -/
abbrev SetPartition (m : ℕ) :=
  Finpartition (Finset.univ : Finset (Fin m))

/-- A set partition of $[m] = \mathrm{Fin}\, m$ having at most $n$ blocks ($\Pi_{m, n}$). -/
abbrev RestrictedSetPartition (m n : ℕ) :=
  {π : SetPartition m // #π.parts ≤ n}

/-- The $n$-restricted $m$-th Bell number
$\Bell(m, n) = \sum_{t=0}^{n} \genfrac{\{}{\}}{0pt}{}{m}{t}$,
counting set partitions of $[m]$ with at most $n$ blocks. -/
def restrictedBellNumber (m n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (n + 1), m.stirlingSecond t

/-- Defining equation for `restrictedBellNumber`. -/
theorem restrictedBellNumber_def (m n : ℕ) :
    restrictedBellNumber m n = ∑ t ∈ Finset.range (n + 1), m.stirlingSecond t :=
  rfl

/-- The cardinality of $\Pi_{m, n}$ equals the $n$-restricted Bell number $\Bell(m, n)$. -/
theorem card_restrictedSetPartition (m n : ℕ) :
    Fintype.card (RestrictedSetPartition m n) = restrictedBellNumber m n := by
  rw [Fintype.card_subtype, restrictedBellNumber_def]
  set F : Finset (SetPartition m) := Finset.univ.filter fun π ↦ #π.parts ≤ n
  have hmaps : ∀ π ∈ F, #π.parts ∈ Finset.range (n + 1) := by
    intro π hπ
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hπ).2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hfilt :
      F.filter (fun π : SetPartition m ↦ #π.parts = t) =
      Finset.univ.filter (fun π : SetPartition m ↦ #π.parts = t) := by
    ext π
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ htn, h⟩⟩
  rw [hfilt, Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]

/-- When $1 \le m$, $\Pi_{m, n}$ has cardinality
$\sum_{t=1}^{n} \genfrac{\{}{\}}{0pt}{}{m}{t}$. -/
theorem card_restrictedSetPartition_pos (m n : ℕ) (hm : 1 ≤ m) :
    Fintype.card (RestrictedSetPartition m n) = ∑ t ∈ Finset.Icc 1 n, m.stirlingSecond t := by
  rw [card_restrictedSetPartition, restrictedBellNumber_def, Finset.range_eq_Ico]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n), Nat.stirlingSecond_succ_zero,
    zero_add]
  rfl

/-! ### Concatenation of multi-indices $(I, J) \in [n]^{l+k}$ -/

/-- Concatenate $I : \mathrm{Fin}\, l \to \mathrm{Fin}\, n$ and
$J : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$ into
$(I, J) : \mathrm{Fin}(l + k) \to \mathrm{Fin}\, n$. -/
def concatTuple {l k n : ℕ} (I : Fin l → Fin n) (J : Fin k → Fin n) : Fin (l + k) → Fin n :=
  Fin.append I J

/-- Defining equation for `concatTuple`. -/
theorem concatTuple_def {l k n : ℕ} (I : Fin l → Fin n) (J : Fin k → Fin n) :
    concatTuple I J = Fin.append I J :=
  rfl

/-- Left projection $I : \mathrm{Fin}\, l \to \mathrm{Fin}\, n$ of a concatenated tuple. -/
def leftTuple {l k n : ℕ} (u : Fin (l + k) → Fin n) : Fin l → Fin n :=
  fun i ↦ u (Fin.castAdd k i)

/-- Right projection $J : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$ of a concatenated tuple. -/
def rightTuple {l k n : ℕ} (u : Fin (l + k) → Fin n) : Fin k → Fin n :=
  fun j ↦ u (Fin.natAdd l j)

@[simp]
theorem leftTuple_concatTuple {l k n : ℕ} (I : Fin l → Fin n) (J : Fin k → Fin n) :
    leftTuple (concatTuple I J) = I := by
  funext i
  simp [leftTuple, concatTuple]

@[simp]
theorem rightTuple_concatTuple {l k n : ℕ} (I : Fin l → Fin n) (J : Fin k → Fin n) :
    rightTuple (concatTuple I J) = J := by
  funext j
  simp [rightTuple, concatTuple]

@[simp]
theorem concatTuple_left_right {l k n : ℕ} (u : Fin (l + k) → Fin n) :
    concatTuple (leftTuple u) (rightTuple u) = u := by
  funext x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · simp [concatTuple, leftTuple]
  · simp [concatTuple, rightTuple]

@[simp]
theorem leftTuple_comp {l k n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin (l + k) → Fin n) :
    leftTuple (σ ∘ u) = σ ∘ leftTuple u :=
  rfl

@[simp]
theorem rightTuple_comp {l k n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin (l + k) → Fin n) :
    rightTuple (σ ∘ u) = σ ∘ rightTuple u :=
  rfl

/-- Bundled equivalence $([n]^l \times [n]^k) \simeq [n]^{l+k}$. -/
def tupleConcatEquiv (l k n : ℕ) :
    (Fin l → Fin n) × (Fin k → Fin n) ≃ (Fin (l + k) → Fin n) where
  toFun p := concatTuple p.1 p.2
  invFun u := (leftTuple u, rightTuple u)
  left_inv p := Prod.ext (leftTuple_concatTuple p.1 p.2) (rightTuple_concatTuple p.1 p.2)
  right_inv u := concatTuple_left_right u

/-- Post-composition with $\sigma \in S_n$ commutes with `concatTuple`. -/
@[simp]
theorem comp_concatTuple {l k n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    σ ∘ concatTuple I J = concatTuple (σ ∘ I) (σ ∘ J) := by
  funext x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp [concatTuple]

/-! ### Fiber set partitions and canonical block labellings -/

/-- The set partition of $[m]$ induced by the fibers of $u : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$,
putting $x, y$ in the same block iff $u(x) = u(y)$. -/
def fiberSetPartition {m n : ℕ} (u : Fin m → Fin n) : SetPartition m where
  parts := (Finset.univ.image u).image fun c ↦ Finset.univ.filter fun x ↦ u x = c
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (by rw [← (Finset.mem_filter.1 hx₁).2, ← (Finset.mem_filter.1 hx₂).2])
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_univ, iff_true]
    refine ⟨Finset.univ.filter fun y ↦ u y = u x, ?_,
      Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩⟩
    exact Finset.mem_image.2 ⟨u x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩, rfl⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨c, hc, hemp⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.ne_empty_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_univ x, (rfl : u x = u x)⟩) hemp

/-- The block of `fiberSetPartition u` containing `x` is `{y | u y = u x}`. -/
@[simp]
theorem fiberSetPartition_part {m n : ℕ} (u : Fin m → Fin n) (x : Fin m) :
    (fiberSetPartition u).part x = Finset.univ.filter fun y ↦ u y = u x := by
  refine (fiberSetPartition u).part_eq_of_mem ?_
    (Finset.mem_filter.2 ⟨Finset.mem_univ x, (rfl : u x = u x)⟩)
  exact Finset.mem_image.2 ⟨u x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩, rfl⟩

/-- Two indices $x, y \in [m]$ lie in the same block of `fiberSetPartition u` iff $u(x) = u(y)$. -/
theorem fiberSetPartition_part_eq_iff {m n : ℕ} (u : Fin m → Fin n) (x y : Fin m) :
    (fiberSetPartition u).part x = (fiberSetPartition u).part y ↔ u x = u y := by
  simp only [fiberSetPartition_part, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ (h x).1 rfl, fun h z ↦ ⟨fun hzx ↦ hzx.trans h, fun hzy ↦ hzy.trans h.symm⟩⟩

/-- The number of blocks of `fiberSetPartition u` equals the cardinality of the image of `u`. -/
theorem card_parts_fiberSetPartition {m n : ℕ} (u : Fin m → Fin n) :
    #(fiberSetPartition u).parts = #(Finset.univ.image u) := by
  rw [fiberSetPartition, Finset.card_image_of_injOn]
  intro c₁ hc₁ c₂ hc₂ heq
  obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.1 hc₁
  have hmem : x₁ ∈ Finset.univ.filter fun x ↦ u x = u x₁ :=
    Finset.mem_filter.2 ⟨Finset.mem_univ x₁, rfl⟩
  dsimp only at heq
  rw [heq] at hmem
  exact (Finset.mem_filter.1 hmem).2

/-- `fiberSetPartition u` has at most $n$ blocks, giving an element of $\Pi_{m, n}$. -/
def fiberRestrictedSetPartition {m n : ℕ} (u : Fin m → Fin n) : RestrictedSetPartition m n :=
  ⟨fiberSetPartition u, by
    rw [card_parts_fiberSetPartition]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩

/-- Post-composing $u$ with $\sigma \in S_n$ leaves `fiberSetPartition u` unchanged. -/
@[simp]
theorem fiberSetPartition_comp_perm {m n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin m → Fin n) :
    fiberSetPartition (σ ∘ u) = fiberSetPartition u := by
  ext B
  simp only [fiberSetPartition, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
    Function.comp_apply, σ.injective.eq_iff]

/-- Post-composing $u$ with $\sigma \in S_n$ leaves `fiberRestrictedSetPartition u` unchanged. -/
@[simp]
theorem fiberRestrictedSetPartition_comp_perm {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin m → Fin n) :
    fiberRestrictedSetPartition (σ ∘ u) = fiberRestrictedSetPartition u :=
  Subtype.ext (fiberSetPartition_comp_perm σ u)

/-- Two tuples $u, v : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ induce the same set partition iff
they lie in the same $S_n$-orbit. -/
theorem fiberSetPartition_eq_iff_exists_perm {m n : ℕ} (u v : Fin m → Fin n) :
    fiberSetPartition u = fiberSetPartition v ↔ ∃ σ : Equiv.Perm (Fin n), σ ∘ u = v := by
  constructor
  · intro hpart
    have huv : ∀ x y : Fin m, u x = u y ↔ v x = v y := fun x y ↦ by
      rw [← fiberSetPartition_part_eq_iff u, hpart, fiberSetPartition_part_eq_iff v]
    let S : Finset (Fin n) := Finset.univ.image u
    let T : Finset (Fin n) := Finset.univ.image v
    have hex : ∀ s : S, ∃ x : Fin m, u x = s.1 := fun s ↦ by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 s.2
      exact ⟨x, hx⟩
    let pick : S → Fin m := fun s ↦ (hex s).choose
    have hpick : ∀ s : S, u (pick s) = s.1 := fun s ↦ (hex s).choose_spec
    let toT : S → T := fun s ↦ ⟨v (pick s), Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
    have htoT_inj : Function.Injective toT := by
      intro s₁ s₂ h
      have hv : v (pick s₁) = v (pick s₂) := congrArg Subtype.val h
      have hu : u (pick s₁) = u (pick s₂) := (huv (pick s₁) (pick s₂)).2 hv
      exact Subtype.ext (by rw [← hpick s₁, hu, hpick s₂])
    have hcard_eq : Fintype.card S = Fintype.card T := by
      simp only [Fintype.card_coe]
      refine Finset.card_bij (fun c hc ↦ v (hex ⟨c, hc⟩).choose)
        (fun c hc ↦ Finset.mem_image_of_mem v (Finset.mem_univ _))
        (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
        (fun d hd ↦ ?_)
      · have hu : u (hex ⟨c₁, hc₁⟩).choose = u (hex ⟨c₂, hc₂⟩).choose :=
          (huv _ _).2 h
        have hc₁_eq : u (hex ⟨c₁, hc₁⟩).choose = c₁ := (hex ⟨c₁, hc₁⟩).choose_spec
        have hc₂_eq : u (hex ⟨c₂, hc₂⟩).choose = c₂ := (hex ⟨c₂, hc₂⟩).choose_spec
        rw [← hc₁_eq, hu, hc₂_eq]
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hd
        refine ⟨u x, Finset.mem_image_of_mem u (Finset.mem_univ x), ?_⟩
        have hu : u (hex ⟨u x, Finset.mem_image_of_mem u (Finset.mem_univ x)⟩).choose = u x :=
          (hex ⟨u x, Finset.mem_image_of_mem u (Finset.mem_univ x)⟩).choose_spec
        exact (huv _ _).1 hu
    let e : S ≃ T := Equiv.ofBijective toT ((Fintype.bijective_iff_injective_and_card toT).2
      ⟨htoT_inj, hcard_eq⟩)
    have hcomp_card : Fintype.card (Sᶜ : Set (Fin n)) = Fintype.card (Tᶜ : Set (Fin n)) := by
      simp only [Fintype.card_compl_set]
      congr 1
    let ec : (Sᶜ : Set (Fin n)) ≃ (Tᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcomp_card
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.Set.sumCompl (S : Set (Fin n))).symm.trans
        ((Equiv.sumCongr e ec).trans (Equiv.Set.sumCompl (T : Set (Fin n))))
    refine ⟨σ, funext fun x ↦ ?_⟩
    have hxS : u x ∈ (S : Set (Fin n)) := Finset.mem_image_of_mem u (Finset.mem_univ x)
    have hσ_apply : σ (u x) = (e ⟨u x, hxS⟩).1 := by
      dsimp only [σ, Equiv.trans_apply]
      rw [Equiv.Set.sumCompl_symm_apply_of_mem hxS]
      rfl
    rw [Function.comp_apply, hσ_apply]
    change v (pick ⟨u x, hxS⟩) = v x
    exact (huv (pick ⟨u x, hxS⟩) x).1 (hpick ⟨u x, hxS⟩)
  · rintro ⟨σ, rfl⟩
    exact (fiberSetPartition_comp_perm σ u).symm

/-! ### Canonical block labelling $(I_\pi, J_\pi)$ and $S_n$-orbits -/

/-- The minimum element of a block $B \in \pi.\mathrm{parts}$. -/
def blockMin {m : ℕ} (π : SetPartition m) (B : π.parts) : Fin m :=
  B.1.min' (π.nonempty_of_mem_parts B.2)

/-- Distinct blocks of $\pi$ have distinct minimum elements. -/
theorem blockMin_injective {m : ℕ} (π : SetPartition m) :
    Function.Injective (blockMin π) := by
  intro B₁ B₂ h
  have hmem₁ : blockMin π B₁ ∈ B₁.1 := Finset.min'_mem B₁.1 (π.nonempty_of_mem_parts B₁.2)
  have hmem₂ : blockMin π B₁ ∈ B₂.1 := h ▸ Finset.min'_mem B₂.1 (π.nonempty_of_mem_parts B₂.2)
  exact Subtype.ext (π.eq_of_mem_parts B₁.2 B₂.2 hmem₁ hmem₂)

/-- The finite set of minimum elements of all blocks of $\pi$. -/
def blockMinSet {m : ℕ} (π : SetPartition m) : Finset (Fin m) :=
  Finset.univ.image (blockMin π)

/-- `blockMinSet π` has cardinality `#π.parts`. -/
theorem card_blockMinSet {m : ℕ} (π : SetPartition m) :
    #(blockMinSet π) = #π.parts := by
  rw [blockMinSet, Finset.card_image_of_injective _ (blockMin_injective π), Finset.card_univ,
    Fintype.card_coe]

/-- Canonical $0$-based block label in `Fin #π.parts` assigned to $x \in [m]$ by ordering the
blocks of $\pi$ in strictly increasing order of their minimum elements (Section 5.2). -/
def blockLabel {m : ℕ} (π : SetPartition m) (x : Fin m) : Fin #π.parts :=
  let b : Fin m := (π.part x).min' (π.nonempty_of_mem_parts (π.part_mem.2 (Finset.mem_univ x)))
  have hb : b ∈ blockMinSet π :=
    Finset.mem_image.2 ⟨⟨π.part x, π.part_mem.2 (Finset.mem_univ x)⟩, Finset.mem_univ _, rfl⟩
  ((blockMinSet π).orderIsoOfFin (card_blockMinSet π)).symm ⟨b, hb⟩

/-- Two elements $x, y \in [m]$ receive the same `blockLabel` iff they lie in the same block of
$\pi$. -/
theorem blockLabel_eq_iff {m : ℕ} (π : SetPartition m) (x y : Fin m) :
    blockLabel π x = blockLabel π y ↔ π.part x = π.part y := by
  rw [blockLabel, blockLabel, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
  dsimp only
  constructor
  · intro hmin
    have hxB : π.part x ∈ π.parts := π.part_mem.2 (Finset.mem_univ x)
    have hyB : π.part y ∈ π.parts := π.part_mem.2 (Finset.mem_univ y)
    have hmem₁ : (π.part x).min' (π.nonempty_of_mem_parts hxB) ∈ π.part x :=
      Finset.min'_mem _ _
    have hmem₂ : (π.part x).min' (π.nonempty_of_mem_parts hxB) ∈ π.part y := by
      rw [hmin]
      exact Finset.min'_mem _ (π.nonempty_of_mem_parts hyB)
    exact π.eq_of_mem_parts hxB hyB hmem₁ hmem₂
  · intro hpart
    congr 1

/-- Canonical block labelling tuple in $[n]^m$ associated to $\pi \in \Pi_{m, n}$. -/
def canonicalTuple {m n : ℕ} (π : RestrictedSetPartition m n) : Fin m → Fin n :=
  fun x ↦ Fin.castLE π.2 (blockLabel π.1 x)

/-- Entry evaluation for `canonicalTuple`. -/
theorem canonicalTuple_apply {m n : ℕ} (π : RestrictedSetPartition m n) (x : Fin m) :
    canonicalTuple π x = Fin.castLE π.2 (blockLabel π.1 x) :=
  rfl

/-- Left half $I_\pi \in [n]^l$ of the canonical block labelling of $\pi \in \Pi_{l+k, n}$. -/
def canonicalLeftTuple {l k n : ℕ} (π : RestrictedSetPartition (l + k) n) : Fin l → Fin n :=
  leftTuple (canonicalTuple π)

/-- Right half $J_\pi \in [n]^k$ of the canonical block labelling of $\pi \in \Pi_{l+k, n}$. -/
def canonicalRightTuple {l k n : ℕ} (π : RestrictedSetPartition (l + k) n) : Fin k → Fin n :=
  rightTuple (canonicalTuple π)

@[simp]
theorem concatTuple_canonicalLeft_canonicalRight {l k n : ℕ}
    (π : RestrictedSetPartition (l + k) n) :
    concatTuple (canonicalLeftTuple π) (canonicalRightTuple π) = canonicalTuple π :=
  concatTuple_left_right (canonicalTuple π)

/-- The fiber partition of `canonicalTuple π` recovers $\pi$ itself. -/
@[simp]
theorem fiberRestrictedSetPartition_canonicalTuple {m n : ℕ} (π : RestrictedSetPartition m n) :
    fiberRestrictedSetPartition (canonicalTuple π) = π := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  have hiff : ∀ x y : Fin m,
      (fiberSetPartition (canonicalTuple π)).part x =
        (fiberSetPartition (canonicalTuple π)).part y ↔ π.1.part x = π.1.part y := by
    intro x y
    rw [fiberSetPartition_part_eq_iff]
    simp only [canonicalTuple, Fin.castLE_inj, blockLabel_eq_iff]
  constructor
  · intro hB
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1
      (by
        have hmem : c ∈ Finset.univ.image (canonicalTuple π) := by
          by_contra hc
          have hemp : (Finset.univ.filter fun y ↦ canonicalTuple π y = c) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hy
            exact hc (hy ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y))
          have hbot : (⊥ : Finset (Fin m)) ∈ (fiberSetPartition (canonicalTuple π)).parts := by
            rw [Finset.bot_eq_empty, ← hemp]
            exact hB
          exact (fiberSetPartition (canonicalTuple π)).bot_notMem hbot
        exact hmem)
    have heq :
        (Finset.univ.filter fun y ↦ canonicalTuple π y = canonicalTuple π x) = π.1.part x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hy : canonicalTuple π y = canonicalTuple π x ↔ π.1.part y = π.1.part x := by
        rw [← fiberSetPartition_part_eq_iff, hiff]
      rw [hy]
      exact ⟨fun h ↦ h ▸ π.1.mem_part (Finset.mem_univ y),
        fun h ↦ π.1.part_eq_of_mem (π.1.part_mem.2 (Finset.mem_univ x)) h⟩
    rw [heq]
    exact π.1.part_mem.2 (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hxB⟩ := π.1.nonempty_of_mem_parts hB
    have hpartB : π.1.part x = B := π.1.part_eq_of_mem hB hxB
    rw [← hpartB]
    have heq : π.1.part x = (fiberSetPartition (canonicalTuple π)).part x := by
      ext y
      rw [fiberSetPartition_part, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hy : canonicalTuple π y = canonicalTuple π x ↔ π.1.part y = π.1.part x := by
        rw [← fiberSetPartition_part_eq_iff, hiff]
      rw [hy]
      exact ⟨fun h ↦ π.1.part_eq_of_mem (π.1.part_mem.2 (Finset.mem_univ x)) h,
        fun h ↦ h ▸ π.1.mem_part (Finset.mem_univ y)⟩
    rw [heq]
    exact (fiberSetPartition (canonicalTuple π)).part_mem.2 (Finset.mem_univ x)

/-- The $S_n$-orbit $O_{S_n}(u)$ of a tuple $u : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$. -/
def snOrbit {m n : ℕ} (u : Fin m → Fin n) : Set (Fin m → Fin n) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦ σ ∘ u

/-- Membership in $O_{S_n}(u)$ unfolds to existence of $\sigma \in S_n$ with
$\sigma \circ u = v$. -/
@[simp]
theorem mem_snOrbit_iff {m n : ℕ} (u v : Fin m → Fin n) :
    v ∈ snOrbit u ↔ ∃ σ : Equiv.Perm (Fin n), σ ∘ u = v :=
  Iff.rfl

/-- A tuple $u \in [n]^m$ lies in $O_{S_n}(u_\pi)$ iff its induced set partition equals $\pi$. -/
theorem mem_snOrbit_canonicalTuple_iff {m n : ℕ} (π : RestrictedSetPartition m n)
    (u : Fin m → Fin n) :
    u ∈ snOrbit (canonicalTuple π) ↔ fiberRestrictedSetPartition u = π := by
  rw [mem_snOrbit_iff, ← fiberSetPartition_eq_iff_exists_perm, eq_comm]
  change (fiberRestrictedSetPartition u).1 =
      (fiberRestrictedSetPartition (canonicalTuple π)).1 ↔
    fiberRestrictedSetPartition u = π
  rw [fiberRestrictedSetPartition_canonicalTuple]
  exact Subtype.ext_iff.symm

/-- Every tuple $u \in [n]^m$ lies in the canonical $S_n$-orbit of its fiber partition. -/
theorem mem_snOrbit_fiberRestrictedSetPartition {m n : ℕ} (u : Fin m → Fin n) :
    u ∈ snOrbit (canonicalTuple (fiberRestrictedSetPartition u)) :=
  (mem_snOrbit_canonicalTuple_iff _ u).2 rfl

/-- Distinct partitions $\pi_1 \ne \pi_2 \in \Pi_{m, n}$ have disjoint $S_n$-orbits. -/
theorem disjoint_snOrbit_canonicalTuple {m n : ℕ} {π₁ π₂ : RestrictedSetPartition m n}
    (hne : π₁ ≠ π₂) :
    Disjoint (snOrbit (canonicalTuple π₁)) (snOrbit (canonicalTuple π₂)) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_snOrbit_canonicalTuple_iff] at hu₁ hu₂
  exact hne (hu₁.symm.trans hu₂)

/-! ### Standard basis $\{X_\pi\}$ of $\mathrm{Hom}_{S_n}(V^{\otimes k}, V^{\otimes l})$ -/

/-- The basis matrix $X_\pi = \sum_{(I, J) \in O_{S_n}((I_\pi, J_\pi))} E_{I, J}$ indexed by
standard tensor-power basis tuples (equation (18)). -/
noncomputable def snBasisMatrix {l k n : ℕ} (π : RestrictedSetPartition (l + k) n) :
    Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ := by
  classical
  exact fun I J ↦ if concatTuple I J ∈ snOrbit (canonicalTuple π) then 1 else 0

/-- Entry evaluation for `snBasisMatrix π`. -/
theorem snBasisMatrix_apply {l k n : ℕ} (π : RestrictedSetPartition (l + k) n)
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    snBasisMatrix π I J =
      by classical exact if concatTuple I J ∈ snOrbit (canonicalTuple π) then 1 else 0 :=
  rfl

/-- `snBasisMatrix π` is invariant under simultaneous $S_n$-action on rows and columns. -/
theorem snBasisMatrix_comp_perm {l k n : ℕ} (π : RestrictedSetPartition (l + k) n)
    (σ : Equiv.Perm (Fin n)) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    snBasisMatrix π (σ ∘ I) (σ ∘ J) = snBasisMatrix π I J := by
  classical
  rw [snBasisMatrix, snBasisMatrix, ← comp_concatTuple, mem_snOrbit_canonicalTuple_iff,
    mem_snOrbit_canonicalTuple_iff, fiberRestrictedSetPartition_comp_perm]

/-- At the canonical representative $(I_\pi, J_\pi)$, `snBasisMatrix π'` equals $1$ iff
$\pi' = \pi$. -/
theorem snBasisMatrix_canonical_apply {l k n : ℕ} (π π' : RestrictedSetPartition (l + k) n) :
    snBasisMatrix π' (canonicalLeftTuple π) (canonicalRightTuple π) =
      if π = π' then 1 else 0 := by
  classical
  rw [snBasisMatrix, concatTuple_canonicalLeft_canonicalRight, mem_snOrbit_canonicalTuple_iff,
    fiberRestrictedSetPartition_canonicalTuple]
  by_cases h : π = π' <;> simp [h]

/-- The $S_n$-equivariant linear map $X_\pi \in \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes k},
(\mathbb{R}^n)^{\otimes l})$ corresponding to $\pi \in \Pi_{l+k, n}$. -/
noncomputable def snBasisIntertwiner {n k l : ℕ} (π : RestrictedSetPartition (l + k) n) :
    Representation.IntertwiningMap (tensorPowerSnRep n k) (tensorPowerSnRep n l) where
  toLinearMap := Matrix.toLin (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
    (snBasisMatrix π)
  isIntertwining' :=
    (toMatrix_snIntertwining_iff n k l _).2 fun τ I J ↦ by
      rw [LinearMap.toMatrix_toLin]
      exact snBasisMatrix_comp_perm π τ I J

/-- Underlying linear map of `snBasisIntertwiner π`. -/
theorem snBasisIntertwiner_toLinearMap {n k l : ℕ} (π : RestrictedSetPartition (l + k) n) :
    (snBasisIntertwiner π).toLinearMap =
      Matrix.toLin (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (snBasisMatrix π) :=
  rfl

/-- The matrix of `snBasisIntertwiner π` in the standard bases is `snBasisMatrix π`. -/
@[simp]
theorem toMatrix_snBasisIntertwiner {n k l : ℕ} (π : RestrictedSetPartition (l + k) n) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
      (snBasisIntertwiner π).toLinearMap = snBasisMatrix π := by
  rw [snBasisIntertwiner_toLinearMap, LinearMap.toMatrix_toLin]

private theorem intertwiningMap_toLinearMap_sum {R G V W : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρV : Representation R G V} {ρW : Representation R G W}
    {ι : Type*} (s : Finset ι) (f : ι → Representation.IntertwiningMap ρV ρW) :
    (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).toLinearMap + ·) ih

/-- Linear independence of $\{X_\pi \mid \pi \in \Pi_{l+k, n}\}$ in
$\mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$. -/
theorem linearIndependent_snBasisIntertwiner (n k l : ℕ) :
    LinearIndependent ℝ (fun π : RestrictedSetPartition (l + k) n ↦ snBasisIntertwiner π) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc π
  have h0 :
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (∑ π', c π' • snBasisIntertwiner π').toLinearMap
        (canonicalLeftTuple π) (canonicalRightTuple π) = 0 := by
    rw [hc]
    simp
  rw [intertwiningMap_toLinearMap_sum] at h0
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_snBasisIntertwiner, Matrix.sum_apply, Matrix.smul_apply,
    snBasisMatrix_canonical_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- Every $f \in \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$
decomposes as a linear combination of $\{X_\pi \mid \pi \in \Pi_{l+k, n}\}$. -/
theorem eq_sum_snBasisIntertwiner {n k l : ℕ}
    (f : Representation.IntertwiningMap (tensorPowerSnRep n k) (tensorPowerSnRep n l)) :
    f = ∑ π : RestrictedSetPartition (l + k) n,
      (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        f.toLinearMap (canonicalLeftTuple π) (canonicalRightTuple π)) •
        snBasisIntertwiner π := by
  apply Representation.IntertwiningMap.ext
  apply (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k)
    (TauCeti.tensorPowerBasis ℝ n l)).injective
  ext I J
  have hM := (toMatrix_snIntertwining_iff n k l f.toLinearMap).1 (fun σ ↦ f.isIntertwining' σ)
  set π₀ : RestrictedSetPartition (l + k) n := fiberRestrictedSetPartition (concatTuple I J)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ ∘ canonicalTuple π₀ = concatTuple I J :=
    mem_snOrbit_fiberRestrictedSetPartition (concatTuple I J)
  have hI : σ ∘ canonicalLeftTuple π₀ = I := by
    have hl := congrArg leftTuple hσ
    simpa [canonicalLeftTuple] using hl
  have hJ : σ ∘ canonicalRightTuple π₀ = J := by
    have hr := congrArg rightTuple hσ
    simpa [canonicalRightTuple] using hr
  rw [intertwiningMap_toLinearMap_sum]
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_snBasisIntertwiner, Matrix.sum_apply, Matrix.smul_apply,
    snBasisMatrix, mem_snOrbit_canonicalTuple_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum :
      (∑ x : RestrictedSetPartition (l + k) n,
        if fiberRestrictedSetPartition (concatTuple I J) = x then
          LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
            f.toLinearMap (canonicalLeftTuple x) (canonicalRightTuple x)
        else 0) =
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        f.toLinearMap (canonicalLeftTuple π₀) (canonicalRightTuple π₀) := by
    rw [Finset.sum_eq_single π₀]
    · simp [π₀]
    · intro x _ hne
      have hne' : π₀ ≠ x := hne.symm
      simp [π₀, hne']
    · intro hmem
      exact absurd (Finset.mem_univ π₀) hmem
  rw [hsum, ← hI, ← hJ, hM σ]

/-- **The standard basis $\{X_\pi \mid \pi \in \Pi_{l+k, n}\}$ of
$\mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$**
(Theorems 5.1 and 5.2). -/
noncomputable def snIntertwiningBasis (n k l : ℕ) :
    Module.Basis (RestrictedSetPartition (l + k) n) ℝ
      (Representation.IntertwiningMap (tensorPowerSnRep n k) (tensorPowerSnRep n l)) :=
  Module.Basis.mk (linearIndependent_snBasisIntertwiner n k l) fun f _ ↦ by
    rw [eq_sum_snBasisIntertwiner f]
    exact Submodule.sum_mem _ fun π _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨π, rfl⟩)

@[simp]
theorem snIntertwiningBasis_apply {n k l : ℕ} (π : RestrictedSetPartition (l + k) n) :
    snIntertwiningBasis n k l π = snBasisIntertwiner π :=
  Module.Basis.mk_apply _ _ π

/-- **Dimension formula for $\mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes k},
(\mathbb{R}^n)^{\otimes l})$** (Theorem 5.2): the dimension equals the $n$-restricted Bell
number $\Bell(l+k, n)$. -/
theorem finrank_snIntertwiningMap (n k l : ℕ) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (tensorPowerSnRep n k) (tensorPowerSnRep n l)) =
      restrictedBellNumber (l + k) n := by
  rw [Module.finrank_eq_card_basis (snIntertwiningBasis n k l), card_restrictedSetPartition]

end Papers.arxiv_2301_10152
