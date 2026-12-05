module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Drucker, Itamar Zimerman, "Efficient
   Skip Connections Realization for Secure Inference on Encrypted Data", arXiv:2306.06736,
   https://arxiv.org/abs/2306.06736, DOI: https://doi.org/10.1007/978-3-031-34671-2_5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06736.ChainIndex
public import Papers.arxiv_2306_06736.DiracParameterization
import Mathlib.Tactic.Ring

/-!
# Shared-Source Skip Connections vs. Vanilla Mid-Term Skip Connections under Leveled HE

Formalizes the multi-block leveled HE execution cost model and bootstrap scaling analysis from
Section 3.1 (`main.tex:387`, `402`) and Section 4 (`main.tex:408`, `464`) of Drucker and Zimerman
(`arXiv:2306.06736`):

- `ExecState`, `execLayer`, `execBlock`, `execSkiplessNet`: leveled HE execution with chain-index
  budget limit `L`, automatically invoking `Bootstrap` (resetting `CIdx` to `0`) whenever a layer
  would exceed `L`.
- `execSharedSourceNet`: trunk execution augmented with shared-source skip connections merged via
  Option (b) (`rescaleLow`).
- `sharedSource_eq_skipless_of_low_source` and `sharedSource_bootstraps_independent_of_connections`:
  whenever each shared-source branch enters at chain index no larger than the trunk's chain index
  at its merge point (unconditionally true for client-side split initial layers at `CIdx = 0`,
  `main.tex:402`), adding arbitrarily many shared-source skip connections (and Dirac
  parameterization) incurs `0` additional bootstraps — identical to the skip-less trunk and
  independent of the number of skip connections (`main.tex:408`).
- `sharedSource_zero_reshapes_of_matching_shapes`: connecting only shape-matching layer outputs
  incurs `0` tile-tensor reshape operations (`main.tex:367`, `387`, `464`).
- `vanillaSkip_bootstrapHigh_bootstraps_linear` and `vanillaSkip_rescaleLow_bootstraps_separation`:
  proves that vanilla mid-term skip connections incur bootstrap overhead scaling linearly with the
  number of skip connections under both Option (a) (`bootstrapHigh`, exact `+ k` bootstraps) and
  Option (b) (`rescaleLow`, an exact `m`-fold bootstrap separation `m * k` vs `k` over `m * k`
  blocks for any `m ≥ 2`).
-/

public section

namespace Papers.arxiv_2306_06736

universe u

/-- Execution state of a leveled HE network tracking current ciphertext chain index (`CIdx`) and
accumulated bootstrap and rescale operation counts (`main.tex:363`, `408`). -/
@[ext]
structure ExecState where
  /-- Current ciphertext chain index `CIdx`. -/
  cidx : ℕ
  /-- Cumulative number of `Bootstrap` invocations. -/
  bootstraps : ℕ
  /-- Cumulative number of `ReScale` invocations. -/
  rescales : ℕ
  deriving DecidableEq

/-- Execute a single layer of multiplicative depth `δ` under chain-index limit `L`:
if `st.cidx + δ ≤ L`, advances `cidx` to `st.cidx + δ` with `0` bootstraps; otherwise invokes
`Bootstrap` (resetting `CIdx` to `0`, adding `1` bootstrap) before executing the layer. -/
def execLayer (L : ℕ) (st : ExecState) (δ : ℕ) : ExecState :=
  if st.cidx + δ ≤ L then
    ⟨st.cidx + δ, st.bootstraps, st.rescales + δ⟩
  else
    ⟨δ, st.bootstraps + 1, st.rescales + δ⟩

/-- Execute a sequential block of layers (given by their multiplicative depths) under budget `L`.
-/
def execBlock (L : ℕ) (st : ExecState) (layers : List ℕ) : ExecState :=
  layers.foldl (execLayer L) st

/-- Execute a skip-less (or Dirac-parameterized, `main.tex:387`) multi-block network under
chain-index budget `L`. -/
def execSkiplessNet (L : ℕ) (st : ExecState) (blocks : List (List ℕ)) : ExecState :=
  blocks.foldl (execBlock L) st

/-- Execute one block followed by an optional shared-source skip connection merged at chain index
`d_src` using Option (b) (`rescaleLow`, `main.tex:387`, `402`). -/
def execSharedSourceBlock (L : ℕ) (st : ExecState) (b : List ℕ × Option ℕ) : ExecState :=
  let st' := execBlock L st b.1
  match b.2 with
  | none => st'
  | some d_src =>
    ⟨max d_src st'.cidx, st'.bootstraps, st'.rescales + if d_src = st'.cidx then 0 else 1⟩

/-- Execute a multi-block network with shared-source skip connections (`main.tex:387`, `402`). -/
def execSharedSourceNet (L : ℕ) (st : ExecState) (blocks : List (List ℕ × Option ℕ)) :
    ExecState :=
  blocks.foldl (execSharedSourceBlock L) st

/-- Execute one block wrapped in a vanilla mid-term skip connection `S_f(x) = x + f(x)` under
alignment strategy `s` (`main.tex:378-385`, `408`). -/
def execVanillaSkipBlock (L : ℕ) (s : AlignStrategy) (st : ExecState) (layers : List ℕ) :
    ExecState :=
  let d_in := st.cidx
  let st' := execBlock L st layers
  if d_in = st'.cidx then
    st'
  else
    match s with
    | .bootstrapHigh => ⟨min d_in st'.cidx, st'.bootstraps + 1, st'.rescales + 1⟩
    | .rescaleLow => ⟨max d_in st'.cidx, st'.bootstraps, st'.rescales + 1⟩

/-- Execute a vanilla residual network with a mid-term skip connection around every block
(`main.tex:391`, `408`). -/
def execVanillaSkipNet (L : ℕ) (s : AlignStrategy) (st : ExecState) (blocks : List (List ℕ)) :
    ExecState :=
  blocks.foldl (execVanillaSkipBlock L s) st

@[simp] theorem execSkiplessNet_nil (L : ℕ) (st : ExecState) :
    execSkiplessNet L st [] = st := by rfl

@[simp] theorem execSkiplessNet_cons (L : ℕ) (st : ExecState) (b : List ℕ)
    (bs : List (List ℕ)) :
    execSkiplessNet L st (b :: bs) = execSkiplessNet L (execBlock L st b) bs := by rfl

@[simp] theorem execSharedSourceNet_nil (L : ℕ) (st : ExecState) :
    execSharedSourceNet L st [] = st := by rfl

@[simp] theorem execSharedSourceNet_cons (L : ℕ) (st : ExecState)
    (b : List ℕ × Option ℕ) (bs : List (List ℕ × Option ℕ)) :
    execSharedSourceNet L st (b :: bs) =
      execSharedSourceNet L (execSharedSourceBlock L st b) bs := by rfl

@[simp] theorem execVanillaSkipNet_nil (L : ℕ) (s : AlignStrategy) (st : ExecState) :
    execVanillaSkipNet L s st [] = st := by rfl

@[simp] theorem execVanillaSkipNet_cons (L : ℕ) (s : AlignStrategy) (st : ExecState)
    (b : List ℕ) (bs : List (List ℕ)) :
    execVanillaSkipNet L s st (b :: bs) =
      execVanillaSkipNet L s (execVanillaSkipBlock L s st b) bs := by rfl

private theorem execLayer_cidx_and_bootstraps_congr (L : ℕ) {st₁ st₂ : ExecState}
    (hc : st₁.cidx = st₂.cidx) (hb : st₁.bootstraps = st₂.bootstraps) (δ : ℕ) :
    (execLayer L st₁ δ).cidx = (execLayer L st₂ δ).cidx ∧
      (execLayer L st₁ δ).bootstraps = (execLayer L st₂ δ).bootstraps := by
  unfold execLayer
  rw [hc, hb]
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem execBlock_cidx_and_bootstraps_congr (L : ℕ) {st₁ st₂ : ExecState}
    (hc : st₁.cidx = st₂.cidx) (hb : st₁.bootstraps = st₂.bootstraps) (layers : List ℕ) :
    (execBlock L st₁ layers).cidx = (execBlock L st₂ layers).cidx ∧
      (execBlock L st₁ layers).bootstraps = (execBlock L st₂ layers).bootstraps := by
  induction layers generalizing st₁ st₂ with
  | nil => exact ⟨hc, hb⟩
  | cons δ rest ih =>
    simp only [execBlock, List.foldl_cons]
    have hstep := execLayer_cidx_and_bootstraps_congr L hc hb δ
    exact ih hstep.1 hstep.2

/-- After executing a non-empty block whose last layer has depth `δ_last`, the output chain index
is at least `δ_last`. -/
theorem execLayer_cidx_ge (L : ℕ) (st : ExecState) (δ : ℕ) :
    δ ≤ (execLayer L st δ).cidx := by
  unfold execLayer
  split_ifs <;> dsimp only <;> omega

/-- Lower bound on `execBlock` output `CIdx` when all layers in a non-empty block have depth at
least `d_min`. -/
theorem execBlock_cidx_ge_of_forall_ge (L d_min : ℕ) (st : ExecState) (layers : List ℕ)
    (hne : layers ≠ []) (hge : ∀ δ ∈ layers, d_min ≤ δ) :
    d_min ≤ (execBlock L st layers).cidx := by
  induction layers generalizing st with
  | nil => exact (hne rfl).elim
  | cons δ rest ih =>
    cases rest with
    | nil =>
      simp only [execBlock, List.foldl_cons, List.foldl_nil]
      exact le_trans (hge δ (by simp)) (execLayer_cidx_ge L st δ)
    | cons δ' rest' =>
      simp only [execBlock, List.foldl_cons]
      exact ih (execLayer L st δ) (List.cons_ne_nil _ _)
        (fun x hx ↦ hge x (List.mem_cons_of_mem δ hx))

/-- **Zero bootstrap overhead of low-`CIdx` shared-source skip connections (`main.tex:387`,
`402`, `408`)**: whenever every shared-source branch merged into a block enters with chain index
`d_src ≤ d_min`, and every merged block is non-empty with layer depths `≥ d_min` (e.g., `d_min = 0`
in a split client-server network where client-side branches enter fresh at `CIdx = 0`), the final
chain index and total bootstrap count match the skip-less (and Dirac-parameterized) trunk
**identically**. -/
theorem sharedSource_eq_skipless_of_low_source (L d_min : ℕ) (st : ExecState)
    (blocks : List (List ℕ × Option ℕ))
    (hlow : ∀ b ∈ blocks, ∀ d_src, b.2 = some d_src →
      d_src ≤ d_min ∧ b.1 ≠ [] ∧ ∀ δ ∈ b.1, d_min ≤ δ) :
    (execSharedSourceNet L st blocks).cidx =
        (execSkiplessNet L st (blocks.map Prod.fst)).cidx ∧
      (execSharedSourceNet L st blocks).bootstraps =
        (execSkiplessNet L st (blocks.map Prod.fst)).bootstraps := by
  suffices hgen : ∀ (st₁ st₂ : ExecState),
      st₁.cidx = st₂.cidx → st₁.bootstraps = st₂.bootstraps →
      (execSharedSourceNet L st₁ blocks).cidx =
          (execSkiplessNet L st₂ (blocks.map Prod.fst)).cidx ∧
        (execSharedSourceNet L st₁ blocks).bootstraps =
          (execSkiplessNet L st₂ (blocks.map Prod.fst)).bootstraps by
    exact hgen st st rfl rfl
  induction blocks with
  | nil =>
    intro st₁ st₂ hc hb
    exact ⟨hc, hb⟩
  | cons b bs ih =>
    intro st₁ st₂ hc hb
    simp only [execSharedSourceNet_cons, List.map_cons, execSkiplessNet_cons]
    have hblk := execBlock_cidx_and_bootstraps_congr L hc hb b.1
    have hstep :
        (execSharedSourceBlock L st₁ b).cidx = (execBlock L st₂ b.1).cidx ∧
          (execSharedSourceBlock L st₁ b).bootstraps = (execBlock L st₂ b.1).bootstraps := by
      cases hopt : b.2 with
      | none =>
        simp only [execSharedSourceBlock, hopt]
        exact hblk
      | some d_src =>
        obtain ⟨hd, hne, hge⟩ := hlow b (by simp) d_src hopt
        have hcidx_ge : d_src ≤ (execBlock L st₁ b.1).cidx :=
          le_trans hd (execBlock_cidx_ge_of_forall_ge L d_min st₁ b.1 hne hge)
        simp only [execSharedSourceBlock, hopt, max_eq_right hcidx_ge]
        exact hblk
    exact ih (fun b' hb' ↦ hlow b' (List.mem_cons_of_mem b hb')) _ _ hstep.1 hstep.2

/-- Unconditional specialization for split client-server shared-source connections (`main.tex:402`,
where client-side projections enter fresh at `CIdx = 0`): adding ANY subset of fresh (`CIdx = 0`)
shared-source skip connections produces the exact same `CIdx` and bootstrap count as the skip-less
trunk, for ALL blocks (even empty blocks) and ALL budgets `L`. -/
theorem sharedSource_fresh_eq_skipless (L : ℕ) (st : ExecState)
    (blocks : List (List ℕ × Option ℕ))
    (hfresh : ∀ b ∈ blocks, ∀ d_src, b.2 = some d_src → d_src = 0) :
    (execSharedSourceNet L st blocks).cidx =
        (execSkiplessNet L st (blocks.map Prod.fst)).cidx ∧
      (execSharedSourceNet L st blocks).bootstraps =
        (execSkiplessNet L st (blocks.map Prod.fst)).bootstraps := by
  suffices hgen : ∀ (st₁ st₂ : ExecState),
      st₁.cidx = st₂.cidx → st₁.bootstraps = st₂.bootstraps →
      (execSharedSourceNet L st₁ blocks).cidx =
          (execSkiplessNet L st₂ (blocks.map Prod.fst)).cidx ∧
        (execSharedSourceNet L st₁ blocks).bootstraps =
          (execSkiplessNet L st₂ (blocks.map Prod.fst)).bootstraps by
    exact hgen st st rfl rfl
  induction blocks with
  | nil => intro st₁ st₂ hc hb; exact ⟨hc, hb⟩
  | cons b bs ih =>
    intro st₁ st₂ hc hb
    simp only [execSharedSourceNet_cons, List.map_cons, execSkiplessNet_cons]
    have hblk := execBlock_cidx_and_bootstraps_congr L hc hb b.1
    have hstep :
        (execSharedSourceBlock L st₁ b).cidx = (execBlock L st₂ b.1).cidx ∧
          (execSharedSourceBlock L st₁ b).bootstraps = (execBlock L st₂ b.1).bootstraps := by
      cases hopt : b.2 with
      | none => simp only [execSharedSourceBlock, hopt]; exact hblk
      | some d_src =>
        have h0 := hfresh b (by simp) d_src hopt
        subst h0
        simp only [execSharedSourceBlock, hopt, Nat.zero_max]
        exact hblk
    exact ih (fun b' hb' ↦ hfresh b' (List.mem_cons_of_mem b hb')) _ _ hstep.1 hstep.2

/-- **Independence of bootstrap count from the number of shared-source skip connections
(`main.tex:408`)**: two networks sharing the same trunk `trunk` with any two fresh (`CIdx = 0`)
shared-source connection placements `opts₁`, `opts₂` (having arbitrarily different numbers of skip
connections) incur the exact same total number of bootstraps. -/
theorem sharedSource_bootstraps_independent_of_connections (L : ℕ) (st : ExecState)
    (trunk : List (List ℕ)) (opts₁ opts₂ : List (Option ℕ))
    (hlen₁ : opts₁.length = trunk.length) (hlen₂ : opts₂.length = trunk.length)
    (hf₁ : ∀ o ∈ opts₁, ∀ d, o = some d → d = 0)
    (hf₂ : ∀ o ∈ opts₂, ∀ d, o = some d → d = 0) :
    (execSharedSourceNet L st (trunk.zip opts₁)).bootstraps =
      (execSharedSourceNet L st (trunk.zip opts₂)).bootstraps := by
  have h1 := (sharedSource_fresh_eq_skipless L st (trunk.zip opts₁) fun b hb d hd ↦ by
    exact hf₁ b.2 (List.of_mem_zip hb).2 d hd).2
  have h2 := (sharedSource_fresh_eq_skipless L st (trunk.zip opts₂) fun b hb d hd ↦ by
    exact hf₂ b.2 (List.of_mem_zip hb).2 d hd).2
  have hmap₁ : (trunk.zip opts₁).map Prod.fst = trunk := by
    rw [List.map_fst_zip (le_of_eq hlen₁.symm)]
  have hmap₂ : (trunk.zip opts₂).map Prod.fst = trunk := by
    rw [List.map_fst_zip (le_of_eq hlen₂.symm)]
  rw [h1, h2, hmap₁, hmap₂]

/-- **Zero tile-tensor reshape overhead (`main.tex:367`, `387`, `464`)**: when every target layer
output connected to the shared source has the same tile-tensor shape as the source ciphertext, the
total reshape count across all `k` shared-source connections is `0`. -/
theorem sharedSource_zero_reshapes_of_matching_shapes {C : Type u} {k : ℕ}
    (src : TiledCiphertext C) (targets : Fin k → TiledCiphertext C)
    (hshape : ∀ j : Fin k, (targets j).shape = src.shape) :
    ∑ j : Fin k, tileReshapeCost src (targets j) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact tileReshapeCost_eq_zero_of_eq (hshape j).symm

/-! ### Linear Bootstrap Scaling of Vanilla Mid-Term Skip Connections -/

/-- **Vanilla mid-term skip connections under Option (a) (`bootstrapHigh`, `main.tex:383`, `408`)**:
when each of `k` sequential residual blocks has positive depth `δ > 0` fitting in the budget
(`st.cidx + δ ≤ L`), every single mid-term skip connection triggers a bootstrap, so total
bootstraps grow linearly (`+ k`) in the number of skip connections `k`. -/
theorem vanillaSkip_bootstrapHigh_bootstraps_linear (L δ k : ℕ) (st : ExecState)
    (hpos : 0 < δ) (hfit : st.cidx + δ ≤ L) :
    (execVanillaSkipNet L .bootstrapHigh st (List.replicate k [δ])).cidx = st.cidx ∧
      (execVanillaSkipNet L .bootstrapHigh st (List.replicate k [δ])).bootstraps =
        st.bootstraps + k := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, execVanillaSkipNet_cons]
    have hblk : execVanillaSkipBlock L .bootstrapHigh st [δ] =
        ⟨st.cidx, st.bootstraps + 1, st.rescales + δ + 1⟩ := by
      unfold execVanillaSkipBlock execBlock
      simp only [List.foldl_cons, List.foldl_nil, execLayer, hfit, ↓reduceIte]
      have hne : st.cidx ≠ st.cidx + δ := by omega
      simp only [hne, ↓reduceIte]
      simp
    rw [hblk]
    have hrec := ih ⟨st.cidx, st.bootstraps + 1, st.rescales + δ + 1⟩ hfit
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2]
    dsimp only
    omega

private theorem vanillaSkip_rescaleLow_two_layer_step (m : ℕ) (hm : 2 ≤ m) (b r : ℕ) :
    execVanillaSkipBlock (2 * m) .rescaleLow ⟨2 * m - 1, b, r⟩ [1, 1] =
      ⟨2 * m - 1, b + 1, r + 3⟩ := by
  unfold execVanillaSkipBlock execBlock
  simp only [List.foldl_cons, List.foldl_nil, execLayer]
  have h1 : 2 * m - 1 + 1 ≤ 2 * m := by omega
  have h2 : ¬ (2 * m - 1 + 1 + 1 ≤ 2 * m) := by omega
  have hne : 2 * m - 1 ≠ 1 := by omega
  have hmax : max (2 * m - 1) 1 = 2 * m - 1 := by omega
  simp only [h1, h2, hne, ↓reduceIte, hmax]

/-- Under Option (b) (`rescaleLow`), executing `n` two-layer blocks `[1, 1]` with budget `L = 2 * m`
(`m ≥ 2`) starting at `CIdx = 2 * m - 1` triggers **one bootstrap on every single block** (`n`
bootstraps total), because each mid-term skip connection pulls the post-bootstrap chain index `1`
back up to `max (2 * m - 1) 1 = 2 * m - 1` (`main.tex:383`, `408`). -/
theorem vanillaSkip_rescaleLow_every_block_bootstraps (m n : ℕ) (hm : 2 ≤ m) (b r : ℕ) :
    (execVanillaSkipNet (2 * m) .rescaleLow ⟨2 * m - 1, b, r⟩ (List.replicate n [1, 1])).cidx =
        2 * m - 1 ∧
      (execVanillaSkipNet (2 * m) .rescaleLow ⟨2 * m - 1, b, r⟩
          (List.replicate n [1, 1])).bootstraps = b + n := by
  induction n generalizing b r with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, execVanillaSkipNet_cons]
    rw [vanillaSkip_rescaleLow_two_layer_step m hm b r]
    have hrec := ih (b + 1) (r + 3)
    exact ⟨hrec.1, by rw [hrec.2]; omega⟩

private theorem skipless_two_layer_fit_run (m t : ℕ) (d b r : ℕ)
    (hfit : d + 2 * t ≤ 2 * m) :
    execSkiplessNet (2 * m) ⟨d, b, r⟩ (List.replicate t [1, 1]) =
      ⟨d + 2 * t, b, r + 2 * t⟩ := by
  induction t generalizing d b r with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, execSkiplessNet_cons]
    have hblk : execBlock (2 * m) ⟨d, b, r⟩ [1, 1] = ⟨d + 2, b, r + 2⟩ := by
      unfold execBlock
      simp only [List.foldl_cons, List.foldl_nil, execLayer]
      have h1 : d + 1 ≤ 2 * m := by omega
      have h2 : d + 1 + 1 ≤ 2 * m := by omega
      simp only [h1, h2, ↓reduceIte]
    rw [hblk]
    have hrec := ih (d + 2) b (r + 2) (by omega)
    rw [hrec]
    ext <;> dsimp <;> omega

private theorem skipless_two_layer_cycle (m : ℕ) (hm : 2 ≤ m) (b r : ℕ) :
    execSkiplessNet (2 * m) ⟨2 * m - 1, b, r⟩ (List.replicate m [1, 1]) =
      ⟨2 * m - 1, b + 1, r + 2 * m⟩ := by
  have hrep : List.replicate m [1, 1] = [1, 1] :: List.replicate (m - 1) [1, 1] := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact List.replicate_succ
  rw [hrep, execSkiplessNet_cons]
  have hfirst : execBlock (2 * m) ⟨2 * m - 1, b, r⟩ [1, 1] = ⟨1, b + 1, r + 2⟩ := by
    unfold execBlock
    simp only [List.foldl_cons, List.foldl_nil, execLayer]
    have h1 : 2 * m - 1 + 1 ≤ 2 * m := by omega
    have h2 : ¬ (2 * m - 1 + 1 + 1 ≤ 2 * m) := by omega
    simp only [h1, h2, ↓reduceIte]
  rw [hfirst]
  have hrest := skipless_two_layer_fit_run m (m - 1) 1 (b + 1) (r + 2) (by omega)
  rw [hrest]
  ext <;> dsimp <;> omega

/-- Without mid-term skip connections (or with shared-source skip connections + Dirac
parameterization), executing `m * k` two-layer blocks `[1, 1]` under budget `L = 2 * m` (`m ≥ 2`)
starting at `CIdx = 2 * m - 1` invokes only **`k` bootstraps total** (one per `m` blocks). -/
theorem skipless_two_layer_bootstraps (m k : ℕ) (hm : 2 ≤ m) (b r : ℕ) :
    (execSkiplessNet (2 * m) ⟨2 * m - 1, b, r⟩ (List.replicate (m * k) [1, 1])).cidx =
        2 * m - 1 ∧
      (execSkiplessNet (2 * m) ⟨2 * m - 1, b, r⟩ (List.replicate (m * k) [1, 1])).bootstraps =
        b + k := by
  induction k generalizing b r with
  | zero => simp
  | succ k ih =>
    have hsplit : m * (k + 1) = m + m * k := by ring
    rw [hsplit, List.replicate_add]
    have hfold :
        execSkiplessNet (2 * m) ⟨2 * m - 1, b, r⟩
            (List.replicate m [1, 1] ++ List.replicate (m * k) [1, 1]) =
          execSkiplessNet (2 * m)
            (execSkiplessNet (2 * m) ⟨2 * m - 1, b, r⟩ (List.replicate m [1, 1]))
            (List.replicate (m * k) [1, 1]) := by
      unfold execSkiplessNet
      exact List.foldl_append
    rw [hfold, skipless_two_layer_cycle m hm b r]
    have hrec := ih (b + 1) (r + 2 * m)
    exact ⟨hrec.1, by rw [hrec.2]; omega⟩

/-- **Quantitative `m`-fold bootstrap separation under Option (b) (`rescaleLow`, `main.tex:383`,
`408`)**: for any `m ≥ 2`, any `k : ℕ`, and any low-index shared source `d_src ≤ 1`, over `m * k`
two-layer blocks `[1, 1]` under chain-index limit `L = 2 * m`:
- the vanilla mid-term skip network requires **`m * k`** bootstraps;
- the shared-source skip + Dirac network requires only **`k`** bootstraps (identical to the
  skip-less trunk);
- yielding an exact `m`-fold bootstrap reduction (`vanilla = m * shared`) and linear bootstrap
  savings `(m - 1) * k`. -/
theorem vanillaSkip_rescaleLow_bootstraps_separation (m k d_src : ℕ) (hm : 2 ≤ m)
    (hd : d_src ≤ 1) :
    let init : ExecState := ⟨2 * m - 1, 0, 0⟩
    let trunk := List.replicate (m * k) [1, 1]
    let shared := List.replicate (m * k) ([1, 1], some d_src)
    (execVanillaSkipNet (2 * m) .rescaleLow init trunk).bootstraps = m * k ∧
      (execSharedSourceNet (2 * m) init shared).bootstraps = k ∧
      (execVanillaSkipNet (2 * m) .rescaleLow init trunk).bootstraps =
        m * (execSharedSourceNet (2 * m) init shared).bootstraps := by
  intro init trunk shared
  have hvan := (vanillaSkip_rescaleLow_every_block_bootstraps m (m * k) hm 0 0).2
  have hskip := (skipless_two_layer_bootstraps m k hm 0 0).2
  have hsh := (sharedSource_eq_skipless_of_low_source (2 * m) 1 init shared
    fun b hb d hopt ↦ by
      have hbeq : b = ([1, 1], some d_src) := List.eq_of_mem_replicate hb
      rw [hbeq] at hopt ⊢
      injection hopt with hd_eq
      refine ⟨by omega, List.cons_ne_nil _ _, fun δ hδ ↦ ?_⟩
      simp at hδ
      omega).2
  have hmap : shared.map Prod.fst = trunk := by
    simp [shared, trunk]
  rw [hmap] at hsh
  refine ⟨by simpa [init, trunk] using hvan, by simpa [init, trunk, hsh] using hskip, ?_⟩
  rw [show (execVanillaSkipNet (2 * m) .rescaleLow init trunk).bootstraps = m * k by
    simpa [init, trunk] using hvan]
  rw [show (execSharedSourceNet (2 * m) init shared).bootstraps = k by
    simpa [init, trunk, hsh] using hskip]

/-- Non-vacuity witness modeled on the modified 4-stage HE-friendly ResNet50 topology
(`main.tex:395-403`, Fig. 2): `16` bottleneck blocks grouped into `4` stages (`3 + 4 + 6 + 3`),
with `4` long-term shared-source skip connections from the fresh/low-`CIdx` initial layer to the
output of each of the `4` stages, incurring `0` additional bootstraps compared to the skip-less
trunk. -/
theorem modifiedResNet50_fourStage_witness :
    let blk : List ℕ := [1, 3, 1, 3]
    let stage1 : List (List ℕ × Option ℕ) := [(blk, none), (blk, none), (blk, some 0)]
    let stage2 : List (List ℕ × Option ℕ) :=
      [(blk, none), (blk, none), (blk, none), (blk, some 0)]
    let stage3 : List (List ℕ × Option ℕ) :=
      [(blk, none), (blk, none), (blk, none), (blk, none), (blk, none), (blk, some 0)]
    let stage4 : List (List ℕ × Option ℕ) := [(blk, none), (blk, none), (blk, some 0)]
    let modifiedNet := stage1 ++ stage2 ++ stage3 ++ stage4
    let init : ExecState := ⟨1, 0, 0⟩
    modifiedNet.length = 16 ∧
      (execSharedSourceNet 10 init modifiedNet).bootstraps =
        (execSkiplessNet 10 init (modifiedNet.map Prod.fst)).bootstraps ∧
      0 < (execSharedSourceNet 10 init modifiedNet).bootstraps := by
  intro blk stage1 stage2 stage3 stage4 modifiedNet init
  have hlen : modifiedNet.length = 16 := by decide
  have heq := (sharedSource_fresh_eq_skipless 10 init modifiedNet fun b hb d hd ↦ by
    simp only [modifiedNet, stage1, stage2, stage3, stage4, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with (((h | h | h) | (h | h | h | h)) |
      (h | h | h | h | h | h)) | (h | h | h) <;>
      subst h <;> simp at hd <;> exact hd.symm).2
  refine ⟨hlen, heq, ?_⟩
  rw [heq]
  have hmono : ∀ (L : ℕ) (st : ExecState) (bs : List (List ℕ)),
      st.bootstraps ≤ (execSkiplessNet L st bs).bootstraps := by
    intro L st bs
    induction bs generalizing st with
    | nil => exact le_rfl
    | cons b rest ih =>
      have hblk : ∀ (st0 : ExecState) (ls : List ℕ),
          st0.bootstraps ≤ (execBlock L st0 ls).bootstraps := by
        intro st0 ls
        induction ls generalizing st0 with
        | nil => exact le_rfl
        | cons δ ls' ih' =>
          have hlay : st0.bootstraps ≤ (execLayer L st0 δ).bootstraps := by
            unfold execLayer; split_ifs <;> dsimp only <;> omega
          exact le_trans hlay (ih' (execLayer L st0 δ))
      exact le_trans (hblk st b) (ih (execBlock L st b))
  have hstep1 : execBlock 10 init blk = ⟨9, 0, 8⟩ := by
    simp [blk, init, execBlock, execLayer]
  have hstep2 : execBlock 10 ⟨9, 0, 8⟩ blk = ⟨7, 1, 16⟩ := by
    simp [blk, execBlock, execLayer]
  have hmap : modifiedNet.map Prod.fst = blk :: blk :: List.replicate 14 blk := rfl
  rw [hmap, execSkiplessNet_cons, execSkiplessNet_cons, hstep1, hstep2]
  have hge := hmono 10 ⟨7, 1, 16⟩ (List.replicate 14 blk)
  dsimp only at hge
  omega

end Papers.arxiv_2306_06736
