module

/-
Source paper attribution (CC BY 4.0):
  Title: Variations on Keeler's Theorem
  Authors: Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Copyright (c) 2023 Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Source: https://arxiv.org/abs/2311.18080
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
    provided without warranties.
  Modifications: Adapted and formalized in Lean 4 for Formal Papers;
    no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2311_18080.Basic

/-!
# Section 2: Keeler's Result via Distinct Transpositions

This module formalizes Equation (1.1) and Section 2 of *Variations on Keeler's Theorem*
(`arXiv:2311.18080`), giving an explicit decomposition of the inverse of any cycle and any
permutation $\sigma \in S_n$ into pairwise distinct transpositions in $S_{n+2} \setminus S_n$ using
two outsiders $x$ and $y$.

## Main declarations

* `outsiderX`, `outsiderY`: the two outsider elements in `Fin (n + 2)`.
* `keeler_swap_inv_eq`, `example_eq_1_1_swap_inv`: Equation (1.1) (`keeler.tex` line 440).
* `keelerBarList`, `keelerBar`: the product $\overline{\tau}_k = \prod_{\ell=2}^k (x\; a_\ell)$
  (`keeler.tex` eq. (2.2)).
* `keelerHatList`, `keelerHat`: Definition 1 (`\label{car_def}`, `keeler.tex` lines 622–630).
* `solve_single_cycle_m_2`, `solve_single_cycle_m_2_isCycle`: Theorem 2.1
  (`\label{solve_single_cycle_m_2}`, `keeler.tex` lines 556–561) and Remark 2.2 ($k + 3$ steps).
* `keelerHat_eq_swap_mul_inv`, `keelerHat_mul_cycle`: Remark 2.3
  (`\label{rewrite_single_cycle_m_2}`, `keeler.tex` lines 632–640).
* `keelerCycleNotationList`, `keeler_general_perm_of_cycleNotation`, `keeler_general_perm`:
  Theorem 2.21 (`keeler.tex` lines 646–657).
* `witness_keeler_general_perm`: concrete non-vacuity witness on `Fin 5`.
-/

public section

namespace Papers.arxiv_2311_18080

section OutsidersTwo

/-- First outsider $x = n + 1$ in `Fin (n + 2)` (0-indexed as `Fin.natAdd n 0`). -/
@[expose]
def outsiderX (n : ℕ) : Fin (n + 2) :=
  Fin.natAdd n 0

/-- Second outsider $y = n + 2$ in `Fin (n + 2)` (0-indexed as `Fin.natAdd n 1`). -/
@[expose]
def outsiderY (n : ℕ) : Fin (n + 2) :=
  Fin.natAdd n 1

/-- Unfolding lemma for `outsiderX`. -/
theorem outsiderX_def (n : ℕ) : outsiderX n = Fin.natAdd n 0 :=
  rfl

/-- Unfolding lemma for `outsiderY`. -/
theorem outsiderY_def (n : ℕ) : outsiderY n = Fin.natAdd n 1 :=
  rfl

/-- The two outsiders `outsiderX n` and `outsiderY n` are distinct. -/
@[simp]
theorem outsiderX_ne_outsiderY (n : ℕ) : outsiderX n ≠ outsiderY n := by
  intro h
  have hval : (outsiderX n : ℕ) = (outsiderY n : ℕ) := congrArg Fin.val h
  simp only [outsiderX_def, outsiderY_def, Fin.val_natAdd] at hval
  omega

/-- No embedded coordinate `Fin.castAdd 2 a` equals `outsiderX n`. -/
@[simp]
theorem castAdd_ne_outsiderX (n : ℕ) (a : Fin n) : Fin.castAdd 2 a ≠ outsiderX n := by
  intro h
  have hval : (Fin.castAdd 2 a : ℕ) = (outsiderX n : ℕ) := congrArg Fin.val h
  simp only [outsiderX_def, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- No embedded coordinate `Fin.castAdd 2 a` equals `outsiderY n`. -/
@[simp]
theorem castAdd_ne_outsiderY (n : ℕ) (a : Fin n) : Fin.castAdd 2 a ≠ outsiderY n := by
  intro h
  have hval : (Fin.castAdd 2 a : ℕ) = (outsiderY n : ℕ) := congrArg Fin.val h
  simp only [outsiderY_def, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- `Equiv.swap (outsiderX n) (outsiderY n)` is a transposition in $S_{n+2} \setminus S_n$. -/
theorem isSwap_and_notMem_swap_outsiders (n : ℕ) :
    (Equiv.swap (outsiderX n) (outsiderY n)).IsSwap ∧
      Equiv.swap (outsiderX n) (outsiderY n) ∉ (embedPerm n 2).range := by
  refine ⟨⟨outsiderX n, outsiderY n, outsiderX_ne_outsiderY n, rfl⟩, ?_⟩
  rw [notMem_range_embedPerm_iff]
  refine ⟨0, ?_⟩
  rw [← outsiderX_def, Equiv.swap_apply_left]
  exact (outsiderX_ne_outsiderY n).symm

/-- `Equiv.swap (outsiderX n) (Fin.castAdd 2 a)` is a transposition in $S_{n+2} \setminus S_n$. -/
theorem isSwap_and_notMem_swap_outsiderX (n : ℕ) (a : Fin n) :
    (Equiv.swap (outsiderX n) (Fin.castAdd 2 a)).IsSwap ∧
      Equiv.swap (outsiderX n) (Fin.castAdd 2 a) ∉ (embedPerm n 2).range := by
  refine ⟨⟨outsiderX n, Fin.castAdd 2 a, (castAdd_ne_outsiderX n a).symm, rfl⟩, ?_⟩
  rw [notMem_range_embedPerm_iff]
  refine ⟨0, ?_⟩
  rw [← outsiderX_def, Equiv.swap_apply_left]
  exact castAdd_ne_outsiderX n a

/-- `Equiv.swap (outsiderY n) (Fin.castAdd 2 a)` is a transposition in $S_{n+2} \setminus S_n$. -/
theorem isSwap_and_notMem_swap_outsiderY (n : ℕ) (a : Fin n) :
    (Equiv.swap (outsiderY n) (Fin.castAdd 2 a)).IsSwap ∧
      Equiv.swap (outsiderY n) (Fin.castAdd 2 a) ∉ (embedPerm n 2).range := by
  refine ⟨⟨outsiderY n, Fin.castAdd 2 a, (castAdd_ne_outsiderY n a).symm, rfl⟩, ?_⟩
  rw [notMem_range_embedPerm_iff]
  refine ⟨1, ?_⟩
  rw [← outsiderY_def, Equiv.swap_apply_left]
  exact castAdd_ne_outsiderY n a

/-- `Equiv.swap (outsiderX n) (outsiderY n)` commutes with any embedded permutation from $S_n$. -/
theorem commute_swap_outsiders_embedPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Commute (Equiv.swap (outsiderX n) (outsiderY n)) (embedPerm n 2 σ) := by
  apply Equiv.Perm.Disjoint.commute
  intro z
  cases z using Fin.addCases with
  | left i =>
    left
    exact Equiv.swap_apply_of_ne_of_ne (castAdd_ne_outsiderX n i) (castAdd_ne_outsiderY n i)
  | right j =>
    right
    exact embedPerm_apply_natAdd n 2 σ j

end OutsidersTwo

section Equation11

/-- Equation (1.1) (`keeler.tex` line 440): for distinct $a_1, a_2, x, y$, the inverse of the
transposition $(a_1\; a_2)$ is $(x\; y)(a_2\; x)(a_1\; y)(a_2\; y)(a_1\; x)$. -/
theorem keeler_swap_inv_eq {α : Type*} [DecidableEq α] {a₁ a₂ x y : α}
    (ha₁₂ : a₁ ≠ a₂) (ha₁x : a₁ ≠ x) (ha₁y : a₁ ≠ y)
    (ha₂x : a₂ ≠ x) (ha₂y : a₂ ≠ y) (hxy : x ≠ y) :
    (Equiv.swap a₁ a₂)⁻¹ =
      Equiv.swap x y * Equiv.swap a₂ x * Equiv.swap a₁ y *
        Equiv.swap a₂ y * Equiv.swap a₁ x := by
  rw [Equiv.swap_inv]
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

/-- Concrete instantiation of Equation (1.1) on `Fin 4` with pairwise distinct transpositions. -/
theorem example_eq_1_1_swap_inv :
    let L : List (Equiv.Perm (Fin 4)) :=
      [Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 0 3, Equiv.swap 1 3, Equiv.swap 0 2]
    L.Nodup ∧ L.prod = (Equiv.swap (0 : Fin 4) 1)⁻¹ := by
  decide

end Equation11

section SingleCycleSection2

/-- List of transpositions $[(x\; a_2), \dots, (x\; a_k)]$ forming $\overline{\tau}_k$
(`keeler.tex` eq. (2.2)). -/
@[expose]
def keelerBarList (n : ℕ) (l : List (Fin n)) : List (Equiv.Perm (Fin (n + 2))) :=
  (l.drop 1).map (fun a => Equiv.swap (outsiderX n) (Fin.castAdd 2 a))

/-- The product $\overline{\tau}_k = \prod_{\ell=2}^k (x\; a_\ell)$ (`keeler.tex` eq. (2.2)). -/
@[expose]
def keelerBar (n : ℕ) (l : List (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  (keelerBarList n l).prod

/-- List of transpositions forming $\widehat{\tau}$ in Definition 1 (`\label{car_def}`,
`keeler.tex` eq. (2.11)). -/
@[expose]
def keelerHatList (n : ℕ) : List (Fin n) → List (Equiv.Perm (Fin (n + 2)))
  | a₁ :: a₂ :: rest =>
      keelerBarList n (a₁ :: a₂ :: rest) ++
        [Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁),
          Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂),
          Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁)]
  | _ => []

/-- Definition 1 (`\label{car_def}`, `keeler.tex` lines 622–630): for a cycle
$\tau = (a_1 \cdots a_k)$ in $S_n$,
$\widehat{\tau} := \overline{\tau}(y\; a_1)(y\; a_2)(x\; a_1)$. -/
@[expose]
def keelerHat (n : ℕ) (l : List (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  (keelerHatList n l).prod

/-- Unfolding lemma for `keelerHat` on a list of length at least `2`. -/
@[simp]
theorem keelerHat_cons_cons (n : ℕ) (a₁ a₂ : Fin n) (rest : List (Fin n)) :
    keelerHat n (a₁ :: a₂ :: rest) =
      keelerBar n (a₁ :: a₂ :: rest) *
        (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
          (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂) *
            Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁))) := by
  simp [keelerHat, keelerHatList, keelerBar]

/-- Length of `keelerHatList n l` is `l.length + 2` when `2 ≤ l.length`. -/
theorem length_keelerHatList {n : ℕ} {l : List (Fin n)} (hlen : 2 ≤ l.length) :
    (keelerHatList n l).length = l.length + 2 := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp [keelerHatList, keelerBarList]

private theorem formPerm_append_singleton {α : Type*} [DecidableEq α]
    {a : α} {rest : List α} {b : α}
    (hnodup : ((a :: rest) ++ [b]).Nodup) :
    ((a :: rest) ++ [b]).formPerm = Equiv.swap a b * (a :: rest).formPerm := by
  induction rest generalizing a with
  | nil =>
    simp [Equiv.swap_comm]
  | cons c tail ih =>
    have hnodup' : ((c :: tail) ++ [b]).Nodup := (List.nodup_cons.mp hnodup).2
    have hmem_head : a ∉ (c :: tail) ++ [b] := (List.nodup_cons.mp hnodup).1
    have hac : a ≠ c := fun h => hmem_head (by simp [h])
    have hab : a ≠ b := fun h => hmem_head (by simp [h])
    have hcb : c ≠ b := by
      have hm := (List.nodup_cons.mp hnodup').1
      exact fun h => hm (by simp [h])
    simp only [List.cons_append] at ih ⊢
    rw [List.formPerm_cons_cons, ih hnodup', List.formPerm_cons_cons, ← mul_assoc, ← mul_assoc]
    congr 1
    clear hnodup hnodup' hmem_head ih tail
    ext z
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    grind

private theorem swap_outsiderX_mul_swap_outsiderX {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Equiv.swap (outsiderX n) (Fin.castAdd 2 b) *
        Equiv.swap (outsiderX n) (Fin.castAdd 2 a) =
      Equiv.swap (outsiderX n) (Fin.castAdd 2 a) *
        Equiv.swap (Fin.castAdd 2 a) (Fin.castAdd 2 b) := by
  have hab' : Fin.castAdd 2 a ≠ Fin.castAdd 2 b := (Fin.castAdd_injective n 2).ne hab
  have hxa : outsiderX n ≠ Fin.castAdd 2 a := (castAdd_ne_outsiderX n a).symm
  have hxb : outsiderX n ≠ Fin.castAdd 2 b := (castAdd_ne_outsiderX n b).symm
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

private theorem commute_swap_outsiderX_outsiderY {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Commute (Equiv.swap (outsiderX n) (Fin.castAdd 2 b))
      (Equiv.swap (outsiderY n) (Fin.castAdd 2 a)) := by
  apply Equiv.Perm.Disjoint.commute
  intro z
  by_cases hzx : z = outsiderX n
  · subst hzx
    right
    exact Equiv.swap_apply_of_ne_of_ne (outsiderX_ne_outsiderY n)
      (castAdd_ne_outsiderX n a).symm
  · by_cases hzb : z = Fin.castAdd 2 b
    · subst hzb
      right
      exact Equiv.swap_apply_of_ne_of_ne (castAdd_ne_outsiderY n b)
        ((Fin.castAdd_injective n 2).ne hab.symm)
    · left
      exact Equiv.swap_apply_of_ne_of_ne hzx hzb

/-- Core inductive identity of Theorem 2.1 (`\label{solve_single_cycle_m_2}`):
$(x\; y)\widehat{\tau} = \tau^{-1}$ in $S_{n+2}$. -/
theorem swap_outsiders_mul_keelerHat {n : ℕ} {l : List (Fin n)}
    (hl : l.Nodup) (hlen : 2 ≤ l.length) :
    Equiv.swap (outsiderX n) (outsiderY n) * keelerHat n l =
      embedPerm n 2 l.formPerm⁻¹ := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · induction rest using List.reverseRecOn with
    | nil =>
      have ha₁₂ : a₁ ≠ a₂ := by simpa using hl
      have ha₁₂' : Fin.castAdd 2 a₁ ≠ Fin.castAdd 2 a₂ :=
        (Fin.castAdd_injective n 2).ne ha₁₂
      have hbar : keelerBar n [a₁, a₂] = Equiv.swap (outsiderX n) (Fin.castAdd 2 a₂) := by
        simp [keelerBar, keelerBarList]
      rw [keelerHat_cons_cons, hbar]
      have hform : embedPerm n 2 ([a₁, a₂] : List (Fin n)).formPerm⁻¹ =
          (Equiv.swap (Fin.castAdd 2 a₁) (Fin.castAdd 2 a₂))⁻¹ := by
        rw [map_inv]
        simp
      rw [hform, keeler_swap_inv_eq ha₁₂' (castAdd_ne_outsiderX n a₁)
        (castAdd_ne_outsiderY n a₁) (castAdd_ne_outsiderX n a₂)
        (castAdd_ne_outsiderY n a₂) (outsiderX_ne_outsiderY n)]
      simp only [Equiv.swap_comm (Fin.castAdd 2 a₂) (outsiderX n),
        Equiv.swap_comm (Fin.castAdd 2 a₁) (outsiderY n),
        Equiv.swap_comm (Fin.castAdd 2 a₂) (outsiderY n),
        Equiv.swap_comm (Fin.castAdd 2 a₁) (outsiderX n), mul_assoc]
    | append_singleton init b ih =>
      have hl_old : (a₁ :: a₂ :: init).Nodup := by
        have h1 : ((a₁ :: a₂ :: init) ++ [b]).Nodup := by simpa using hl
        exact (List.nodup_append.mp h1).1
      have hb_notMem : b ∉ a₁ :: a₂ :: init := by
        have h1 : ((a₁ :: a₂ :: init) ++ [b]).Nodup := by simpa using hl
        intro hb
        exact (List.nodup_append.mp h1).2.2 b hb b (List.mem_singleton_self b) rfl
      have ha₁b : a₁ ≠ b := fun h => hb_notMem (by simp [h])
      have ha₂b : a₂ ≠ b := fun h => hb_notMem (by simp [h])
      have hbar_step :
          keelerBar n (a₁ :: a₂ :: (init ++ [b])) =
            keelerBar n (a₁ :: a₂ :: init) *
              Equiv.swap (outsiderX n) (Fin.castAdd 2 b) := by
        simp [keelerBar, keelerBarList, List.drop, mul_assoc]
      have hcomm1 := (commute_swap_outsiderX_outsiderY ha₁b).eq
      have hcomm2 := (commute_swap_outsiderX_outsiderY ha₂b).eq
      have htail_eq :
          Equiv.swap (outsiderX n) (Fin.castAdd 2 b) *
              (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
                (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂) *
                  Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁))) =
            (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
              (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂) *
                Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁))) *
              Equiv.swap (Fin.castAdd 2 a₁) (Fin.castAdd 2 b) := by
        calc
          Equiv.swap (outsiderX n) (Fin.castAdd 2 b) *
              (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
                (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂) *
                  Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁)))
            = Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
                (Equiv.swap (outsiderX n) (Fin.castAdd 2 b) *
                  Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂)) *
                Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁) := by
              rw [← mul_assoc, ← mul_assoc, hcomm1]
              group
          _ = Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
                Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂) *
                (Equiv.swap (outsiderX n) (Fin.castAdd 2 b) *
                  Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁)) := by
              rw [hcomm2]
              group
          _ = (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁) *
                (Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂) *
                  Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁))) *
                Equiv.swap (Fin.castAdd 2 a₁) (Fin.castAdd 2 b) := by
              rw [swap_outsiderX_mul_swap_outsiderX ha₁b]
              group
      have hhat_step :
          keelerHat n (a₁ :: a₂ :: (init ++ [b])) =
            keelerHat n (a₁ :: a₂ :: init) *
              Equiv.swap (Fin.castAdd 2 a₁) (Fin.castAdd 2 b) := by
        rw [keelerHat_cons_cons, hbar_step, mul_assoc, htail_eq, keelerHat_cons_cons]
        group
      rw [hhat_step, ← mul_assoc, ih hl_old (by simp)]
      have hl_app : ((a₁ :: a₂ :: init) ++ [b]).Nodup := by simpa using hl
      have hfp : (a₁ :: a₂ :: (init ++ [b])).formPerm =
          Equiv.swap a₁ b * (a₁ :: a₂ :: init).formPerm := by
        simpa using formPerm_append_singleton hl_app
      rw [hfp, mul_inv_rev, Equiv.swap_inv, map_mul, embedPerm_swap]

/-- Remark 2.3 (`\label{rewrite_single_cycle_m_2}`, `keeler.tex` lines 632–636):
$\widehat{\tau} = (x\; y)\tau^{-1}$. -/
theorem keelerHat_eq_swap_mul_inv {n : ℕ} {l : List (Fin n)}
    (hl : l.Nodup) (hlen : 2 ≤ l.length) :
    keelerHat n l =
      Equiv.swap (outsiderX n) (outsiderY n) * embedPerm n 2 l.formPerm⁻¹ := by
  rw [← swap_outsiders_mul_keelerHat hl hlen, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Remark 2.3 (`\label{rewrite_single_cycle_m_2}`, `keeler.tex` eq. (2.12)):
$\widehat{\tau}\tau = (x\; y)$. -/
theorem keelerHat_mul_cycle {n : ℕ} {l : List (Fin n)}
    (hl : l.Nodup) (hlen : 2 ≤ l.length) :
    keelerHat n l * embedPerm n 2 l.formPerm =
      Equiv.swap (outsiderX n) (outsiderY n) := by
  rw [keelerHat_eq_swap_mul_inv hl hlen, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Every element of `keelerHatList n l` is a transposition in $S_{n+2} \setminus S_n$ moving
some embedded coordinate `Fin.castAdd 2 c` with `c ∈ l` to an outsider, and never swaps the two
outsiders with each other. -/
private theorem mem_keelerHatList_characterization {n : ℕ} {l : List (Fin n)}
    {μ : Equiv.Perm (Fin (n + 2))} (hμ : μ ∈ keelerHatList n l) :
    μ.IsSwap ∧ μ ∉ (embedPerm n 2).range ∧
      μ ≠ Equiv.swap (outsiderX n) (outsiderY n) ∧
      ∃ c ∈ l, μ = Equiv.swap (outsiderX n) (Fin.castAdd 2 c) ∨
        μ = Equiv.swap (outsiderY n) (Fin.castAdd 2 c) := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp [keelerHatList] at hμ
  · simp [keelerHatList] at hμ
  · simp only [keelerHatList, keelerBarList, List.drop, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with ⟨c, hc, rfl⟩ | rfl | rfl | rfl
    · have hc_mem : c ∈ a₂ :: rest := List.mem_cons.mpr hc
      refine ⟨(isSwap_and_notMem_swap_outsiderX n c).1,
        (isSwap_and_notMem_swap_outsiderX n c).2, ?_, c,
        List.mem_cons_of_mem a₁ hc_mem, Or.inl rfl⟩
      intro heq
      have hval := congrFun (congrArg DFunLike.coe heq) (outsiderX n)
      simp only [Equiv.swap_apply_left] at hval
      exact castAdd_ne_outsiderY n c hval
    · refine ⟨(isSwap_and_notMem_swap_outsiderY n a₁).1,
        (isSwap_and_notMem_swap_outsiderY n a₁).2, ?_, a₁, by simp, Or.inr rfl⟩
      intro heq
      have hval := congrFun (congrArg DFunLike.coe heq) (outsiderY n)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hval
      exact castAdd_ne_outsiderX n a₁ hval
    · refine ⟨(isSwap_and_notMem_swap_outsiderY n a₂).1,
        (isSwap_and_notMem_swap_outsiderY n a₂).2, ?_, a₂, by simp, Or.inr rfl⟩
      intro heq
      have hval := congrFun (congrArg DFunLike.coe heq) (outsiderY n)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hval
      exact castAdd_ne_outsiderX n a₂ hval
    · refine ⟨(isSwap_and_notMem_swap_outsiderX n a₁).1,
        (isSwap_and_notMem_swap_outsiderX n a₁).2, ?_, a₁, by simp, Or.inl rfl⟩
      intro heq
      have hval := congrFun (congrArg DFunLike.coe heq) (outsiderX n)
      simp only [Equiv.swap_apply_left] at hval
      exact castAdd_ne_outsiderY n a₁ hval

private theorem swap_outsiderX_ne_outsiderY (n : ℕ) (a b : Fin n) :
    Equiv.swap (outsiderX n) (Fin.castAdd 2 a) ≠
      Equiv.swap (outsiderY n) (Fin.castAdd 2 b) := by
  intro heq
  have hval := congrFun (congrArg DFunLike.coe heq) (outsiderX n)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (outsiderX_ne_outsiderY n)
    (castAdd_ne_outsiderX n b).symm] at hval
  exact castAdd_ne_outsiderX n a hval

/-- `keelerHatList n l` has no duplicate transpositions when `l` is `Nodup`. -/
theorem nodup_keelerHatList {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    (keelerHatList n l).Nodup := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · simp [keelerHatList]
  · simp [keelerHatList]
  · have ha₁_notMem : a₁ ∉ a₂ :: rest := (List.nodup_cons.mp hl).1
    have htail_nodup : (a₂ :: rest).Nodup := (List.nodup_cons.mp hl).2
    have ha₁₂ : a₁ ≠ a₂ := fun h => ha₁_notMem (by simp [h])
    have hbar_nodup : (keelerBarList n (a₁ :: a₂ :: rest)).Nodup := by
      simp only [keelerBarList, List.drop]
      refine htail_nodup.map ?_
      intro c₁ c₂ heq
      have hval := congrFun (congrArg DFunLike.coe heq) (outsiderX n)
      simp only [Equiv.swap_apply_left] at hval
      exact Fin.castAdd_injective n 2 hval
    have h3_nodup :
        ([Equiv.swap (outsiderY n) (Fin.castAdd 2 a₁),
          Equiv.swap (outsiderY n) (Fin.castAdd 2 a₂),
          Equiv.swap (outsiderX n) (Fin.castAdd 2 a₁)] :
            List (Equiv.Perm (Fin (n + 2)))).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, (swap_outsiderX_ne_outsiderY n a₁ a₁).symm⟩
        intro heq
        have hval := congrFun (congrArg DFunLike.coe heq) (outsiderY n)
        simp only [Equiv.swap_apply_left] at hval
        exact ha₁₂ (Fin.castAdd_injective n 2 hval)
      · simp only [List.mem_singleton]
        exact (swap_outsiderX_ne_outsiderY n a₁ a₂).symm
    rw [keelerHatList, List.nodup_append]
    refine ⟨hbar_nodup, h3_nodup, ?_⟩
    intro μ₁ hμ₁ μ₂ hμ₂ heq
    simp only [keelerBarList, List.drop, List.mem_map] at hμ₁
    obtain ⟨c, hc, rfl⟩ := hμ₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ₂
    rcases hμ₂ with rfl | rfl | rfl
    · exact swap_outsiderX_ne_outsiderY n c a₁ heq
    · exact swap_outsiderX_ne_outsiderY n c a₂ heq
    · have hval := congrFun (congrArg DFunLike.coe heq) (outsiderX n)
      simp only [Equiv.swap_apply_left] at hval
      have hca₁ : c = a₁ := Fin.castAdd_injective n 2 hval
      exact ha₁_notMem (hca₁ ▸ hc)

/-- Theorem 2.1 (`\label{solve_single_cycle_m_2}`, `keeler.tex` lines 556–561) and Remark 2.2
(line 618): for any cycle list `l` of length $k \ge 2$ in `Fin n`, the $k + 3$ transpositions
$(x\; y) :: \widehat{\tau}$ in $S_{n+2} \setminus S_n$ are pairwise distinct and multiply to
$\tau^{-1}$. -/
theorem solve_single_cycle_m_2 {n : ℕ} {l : List (Fin n)}
    (hl : l.Nodup) (hlen : 2 ≤ l.length) :
    let L := Equiv.swap (outsiderX n) (outsiderY n) :: keelerHatList n l
    L.prod = embedPerm n 2 l.formPerm⁻¹ ∧
      L.length = l.length + 3 ∧
      L.Nodup ∧
      ∀ μ ∈ L, μ.IsSwap ∧ μ ∉ (embedPerm n 2).range := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.prod_cons, ← keelerHat, swap_outsiders_mul_keelerHat hl hlen]
  · rw [List.length_cons, length_keelerHatList hlen]
  · rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_keelerHatList hl⟩
    exact (mem_keelerHatList_characterization hmem).2.2.1 rfl
  · intro μ hμ
    rcases List.mem_cons.mp hμ with rfl | hmem
    · exact isSwap_and_notMem_swap_outsiders n
    · exact ⟨(mem_keelerHatList_characterization hmem).1,
        (mem_keelerHatList_characterization hmem).2.1⟩

/-- Cycle-level form of Theorem 2.1 (`\label{solve_single_cycle_m_2}`): the inverse of any cycle
$\tau \in S_n$ can be written as a product of $|\mathrm{supp}(\tau)| + 3$ pairwise distinct
transpositions in $S_{n+2} \setminus S_n$. -/
theorem solve_single_cycle_m_2_isCycle {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ.IsCycle) :
    ∃ L : List (Equiv.Perm (Fin (n + 2))),
      L.prod = embedPerm n 2 τ⁻¹ ∧
        L.length = τ.support.card + 3 ∧
        L.Nodup ∧
        ∀ μ ∈ L, μ.IsSwap ∧ μ ∉ (embedPerm n 2).range := by
  obtain ⟨x, hx⟩ := hτ.nonempty_support
  let l := τ.toList x
  have hl : l.Nodup := Equiv.Perm.nodup_toList τ x
  have hlen : 2 ≤ l.length := by
    rw [Equiv.Perm.length_toList, hτ.cycleOf_eq (Equiv.Perm.mem_support.mp hx)]
    exact hτ.two_le_card_support
  have hfp : l.formPerm = τ := by
    rw [Equiv.Perm.formPerm_toList, hτ.cycleOf_eq (Equiv.Perm.mem_support.mp hx)]
  have hcard : l.length = τ.support.card := by
    rw [← card_support_formPerm hl hlen, hfp]
  obtain ⟨hprod, hLlen, hnodup, hswaps⟩ := solve_single_cycle_m_2 hl hlen
  refine ⟨Equiv.swap (outsiderX n) (outsiderY n) :: keelerHatList n l, ?_, ?_, hnodup, hswaps⟩
  · simpa [hfp] using hprod
  · omega

end SingleCycleSection2

section GeneralPermSection2

/-- Explicit transposition list in $S_{n+2} \setminus S_n$ inverting a permutation given by
disjoint cycle notation `p` (`keeler.tex` Theorem 2.21, lines 650–654). -/
@[expose]
def keelerCycleNotationList (n : ℕ) (p : List (List (Fin n))) :
    List (Equiv.Perm (Fin (n + 2))) :=
  if p.length % 2 = 1 then
    Equiv.swap (outsiderX n) (outsiderY n) :: p.reverse.flatMap (keelerHatList n)
  else
    p.reverse.flatMap (keelerHatList n)

private theorem prod_keelerHat_mul_prod {n : ℕ} :
    ∀ {p : List (List (Fin n))},
      (∀ l ∈ p, l.Nodup ∧ 2 ≤ l.length) →
      (p.reverse.map (keelerHat n)).prod * embedPerm n 2 (p.map List.formPerm).prod =
        Equiv.swap (outsiderX n) (outsiderY n) ^ p.length
  | [], _ => by simp
  | l :: qs, hp => by
    have hl : l.Nodup ∧ 2 ≤ l.length := hp l (List.mem_cons_self ..)
    have hqs : ∀ l' ∈ qs, l'.Nodup ∧ 2 ≤ l'.length :=
      fun l' hl' => hp l' (List.mem_cons_of_mem _ hl')
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_cons, List.prod_cons, map_mul]
    calc
      (qs.reverse.map (keelerHat n)).prod * keelerHat n l *
          (embedPerm n 2 l.formPerm * embedPerm n 2 (qs.map List.formPerm).prod)
        = (qs.reverse.map (keelerHat n)).prod *
            (keelerHat n l * embedPerm n 2 l.formPerm) *
            embedPerm n 2 (qs.map List.formPerm).prod := by group
      _ = (qs.reverse.map (keelerHat n)).prod *
            (Equiv.swap (outsiderX n) (outsiderY n) *
              embedPerm n 2 (qs.map List.formPerm).prod) := by
          rw [keelerHat_mul_cycle hl.1 hl.2, mul_assoc]
      _ = (qs.reverse.map (keelerHat n)).prod *
            embedPerm n 2 (qs.map List.formPerm).prod *
            Equiv.swap (outsiderX n) (outsiderY n) := by
          rw [(commute_swap_outsiders_embedPerm n (qs.map List.formPerm).prod).eq, mul_assoc]
      _ = Equiv.swap (outsiderX n) (outsiderY n) ^ (l :: qs).length := by
          rw [prod_keelerHat_mul_prod hqs, List.length_cons, pow_succ]

private theorem swap_outsiders_pow_even (n k : ℕ) :
    Equiv.swap (outsiderX n) (outsiderY n) ^ (2 * k) = 1 := by
  rw [pow_mul, sq, Equiv.swap_mul_self, one_pow]

private theorem prod_flatMap_keelerHatList (n : ℕ) (q : List (List (Fin n))) :
    (q.flatMap (keelerHatList n)).prod = (q.map (keelerHat n)).prod := by
  induction q with
  | nil => simp
  | cons l qs ih =>
    rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ← keelerHat, ih]

private theorem nodup_flatMap_keelerHatList {n : ℕ} {q : List (List (Fin n))}
    (hq : q.flatten.Nodup) :
    (q.flatMap (keelerHatList n)).Nodup := by
  induction q with
  | nil => simp
  | cons l qs ih =>
    rw [List.flatten_cons, List.nodup_append] at hq
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_keelerHatList hq.1, ih hq.2.1, ?_⟩
    intro μ₁ hμ₁ μ₂ hμ₂ heq
    subst heq
    obtain ⟨_, _, _, c₁, hc₁, hform₁⟩ := mem_keelerHatList_characterization hμ₁
    obtain ⟨l₂, hl₂, hμ₁_l₂⟩ := List.mem_flatMap.mp hμ₂
    obtain ⟨_, _, _, c₂, hc₂, hform₂⟩ := mem_keelerHatList_characterization hμ₁_l₂
    have hc₂_flat : c₂ ∈ qs.flatten := List.mem_flatten.mpr ⟨l₂, hl₂, hc₂⟩
    rcases hform₁ with h1 | h1
    · rcases hform₂ with h2 | h2
      · have hval := congrFun (congrArg DFunLike.coe (h1.symm.trans h2)) (outsiderX n)
        simp only [Equiv.swap_apply_left] at hval
        exact hq.2.2 c₁ hc₁ c₂ hc₂_flat (Fin.castAdd_injective n 2 hval)
      · exact swap_outsiderX_ne_outsiderY n c₁ c₂ (h1.symm.trans h2)
    · rcases hform₂ with h2 | h2
      · exact swap_outsiderX_ne_outsiderY n c₂ c₁ (h2.symm.trans h1)
      · have hval := congrFun (congrArg DFunLike.coe (h1.symm.trans h2)) (outsiderY n)
        simp only [Equiv.swap_apply_left] at hval
        exact hq.2.2 c₁ hc₁ c₂ hc₂_flat (Fin.castAdd_injective n 2 hval)

/-- Theorem 2.21 (`keeler.tex` lines 646–657, explicit cycle-notation form): for any permutation
$\sigma \in S_n$ with disjoint cycle notation `p`, `keelerCycleNotationList n p` is a list of
pairwise distinct transpositions in $S_{n+2} \setminus S_n$ whose product is $\sigma^{-1}$. -/
theorem keeler_general_perm_of_cycleNotation {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {p : List (List (Fin n))} (hp : σ.IsCycleNotation p) :
    let L := keelerCycleNotationList n p
    L.prod = embedPerm n 2 σ⁻¹ ∧
      L.Nodup ∧
      ∀ μ ∈ L, μ.IsSwap ∧ μ ∉ (embedPerm n 2).range := by
  have hp_props : ∀ l ∈ p, l.Nodup ∧ 2 ≤ l.length :=
    fun l hl => ⟨hp.nodup hl, hp.two_le_length l hl⟩
  have hrev_flat_nodup : p.reverse.flatten.Nodup := by
    obtain ⟨hn, hd⟩ := List.nodup_flatten.mp hp.nodup_flatten
    refine List.nodup_flatten.mpr ⟨fun l hl => hn l (List.mem_reverse.mp hl), ?_⟩
    rw [List.pairwise_reverse]
    exact hd.imp fun h => h.symm
  have hflat_nodup : (p.reverse.flatMap (keelerHatList n)).Nodup :=
    nodup_flatMap_keelerHatList hrev_flat_nodup
  have hmul := prod_keelerHat_mul_prod hp_props
  rw [hp.prod_map_formPerm] at hmul
  dsimp only [keelerCycleNotationList]
  split_ifs with hodd
  · refine ⟨?_, ?_, ?_⟩
    · rw [List.prod_cons, prod_flatMap_keelerHatList]
      have hlen : p.length = 2 * (p.length / 2) + 1 := by omega
      have hpow : Equiv.swap (outsiderX n) (outsiderY n) ^ p.length =
          Equiv.swap (outsiderX n) (outsiderY n) := by
        rw [hlen, pow_succ, swap_outsiders_pow_even, one_mul]
      rw [hpow] at hmul
      apply mul_right_cancel (b := embedPerm n 2 σ)
      rw [mul_assoc, hmul, Equiv.swap_mul_self, ← map_mul, inv_mul_cancel, map_one]
    · rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hflat_nodup⟩
      obtain ⟨l, _, hmem_l⟩ := List.mem_flatMap.mp hmem
      exact (mem_keelerHatList_characterization hmem_l).2.2.1 rfl
    · intro μ hμ
      rcases List.mem_cons.mp hμ with rfl | hmem
      · exact isSwap_and_notMem_swap_outsiders n
      · obtain ⟨l, _, hmem_l⟩ := List.mem_flatMap.mp hmem
        exact ⟨(mem_keelerHatList_characterization hmem_l).1,
          (mem_keelerHatList_characterization hmem_l).2.1⟩
  · refine ⟨?_, hflat_nodup, ?_⟩
    · rw [prod_flatMap_keelerHatList]
      have hlen : p.length = 2 * (p.length / 2) := by omega
      have hpow : Equiv.swap (outsiderX n) (outsiderY n) ^ p.length = 1 := by
        rw [hlen, swap_outsiders_pow_even]
      rw [hpow] at hmul
      apply mul_right_cancel (b := embedPerm n 2 σ)
      rw [hmul, ← map_mul, inv_mul_cancel, map_one]
    · intro μ hμ
      obtain ⟨l, _, hmem_l⟩ := List.mem_flatMap.mp hμ
      exact ⟨(mem_keelerHatList_characterization hmem_l).1,
        (mem_keelerHatList_characterization hmem_l).2.1⟩

/-- Theorem 2.21 (`keeler.tex` lines 646–657): for every permutation $\sigma \in S_n$,
$\sigma^{-1}$ can be written as a product of pairwise distinct transpositions in
$S_{n+2} \setminus S_n$ (nonempty whenever $\sigma \neq 1$). -/
theorem keeler_general_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ L : List (Equiv.Perm (Fin (n + 2))),
      L.prod = embedPerm n 2 σ⁻¹ ∧
        L.Nodup ∧
        (σ ≠ 1 → L ≠ []) ∧
        ∀ μ ∈ L, μ.IsSwap ∧ μ ∉ (embedPerm n 2).range := by
  obtain ⟨p, hp⟩ := perm_exists_isCycleNotation σ
  obtain ⟨hprod, hnodup, hswaps⟩ := keeler_general_perm_of_cycleNotation hp
  refine ⟨keelerCycleNotationList n p, hprod, hnodup, ?_, hswaps⟩
  intro hne hnil
  apply hne
  by_cases hodd : p.length % 2 = 1
  · simp [keelerCycleNotationList, hodd] at hnil
  · simp only [keelerCycleNotationList, hodd, ↓reduceIte] at hnil
    rcases p with _ | ⟨l, qs⟩
    · exact (Equiv.Perm.isCycleNotation_nil_iff.mp hp)
    · have hl2 : 2 ≤ l.length := hp.two_le_length l (List.mem_cons_self ..)
      have hlen_pos : 0 < (keelerHatList n l).length := by
        rw [length_keelerHatList hl2]
        omega
      have hsub : keelerHatList n l = [] := by
        have hmem : ∀ x ∈ keelerHatList n l, x ∈ (l :: qs).reverse.flatMap (keelerHatList n) := by
          intro x hx
          exact List.mem_flatMap.mpr ⟨l, by simp, hx⟩
        rw [hnil] at hmem
        cases hkl : keelerHatList n l with
        | nil => rfl
        | cons x xs => exact False.elim (List.not_mem_nil (hmem x (by simp [hkl])))
      simp [hsub] at hlen_pos

/-- Concrete non-vacuity witness for Theorem 2.21 (`keeler_general_perm`) on `Fin 5` with two
disjoint cycles `(0 1)(2 3 4)`. -/
theorem witness_keeler_general_perm :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * ([2, 3, 4] : List (Fin 5)).formPerm
    ∃ L : List (Equiv.Perm (Fin 7)),
      L ≠ [] ∧ L.prod = embedPerm 5 2 σ⁻¹ ∧ L.Nodup ∧
        ∀ μ ∈ L, μ.IsSwap ∧ μ ∉ (embedPerm 5 2).range := by
  intro σ
  have hne : σ ≠ 1 := by decide
  obtain ⟨L, hprod, hnodup, hnonempty, hswaps⟩ := keeler_general_perm σ
  exact ⟨L, hnonempty hne, hprod, hnodup, hswaps⟩

end GeneralPermSection2

end Papers.arxiv_2311_18080

end
