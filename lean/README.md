# Linear-time exact uniform sampling on integer fibers

Lean 4 formalization accompanying [the paper](../main.pdf) by Ayu Tukimiya.

For a fixed integer matrix $A$, let $F_A(b)$ be the set of nonnegative integer vectors $x$ satisfying $Ax=b$. The main declaration is [`LinearFiber.EffectiveFinal.effective_main`](LinearFiber/EffectiveFinal.lean#L328). It gives one machine for each $A$ and bounds its cost for **every** right-hand side $b$.

## Check the proof

Install [elan](https://github.com/leanprover/elan) and Git. The project pins Lean and mathlib to **v4.36.0**. From a fresh checkout, use a Bash shell with Lake on your path.

```sh
git clone https://github.com/satoof2/linear-time-integer-fibers.git
cd linear-time-integer-fibers/lean
lake exe cache get
./scripts/check.sh --all
```

The cache command downloads prebuilt mathlib artifacts. The [check script](scripts/check.sh) builds the library, checks that [the aggregate module](LinearFiber.lean) imports every source module, audits axiom dependencies and replays each project module in the Lean kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Replay uses up to four concurrent processes.

For a narrower check, run `./scripts/check.sh LinearFiber.EffectiveFinal`. This builds its dependencies, audits the imported project declarations and replays the selected module. To inspect the statement in a Lean editor, open a file in this project containing

```lean
import LinearFiber.EffectiveFinal

#check LinearFiber.EffectiveFinal.effective_main
#print axioms LinearFiber.EffectiveFinal.effective_main
```

## The fixed-matrix theorem

The machine reads an ordinary binary tuple of length parameter $L$. The bit model uses a fixed number of independently moving heads. Input conversion, classification, failed trials and writing the output all count toward the time bound.

* In deterministic $O_A(L)$ time the machine classifies the fiber as empty, finite nonempty or infinite. Empty and infinite fibers require no random bits and produce no sample.
* For a finite nonempty fiber $F$, the machine halts almost surely. It writes each $x$ in $F$ with probability exactly $1/|F|$ and writes no vector outside $F$.
* The expected total time is $O_A(L)$. The expected number of independent fair bits is at most $\log_2 |F| + C_A$, where $C_A$ depends only on $A$.

The proof separates fixed data from input-dependent work. [Table generation](LinearFiber/EffectiveTables.lean) determines the sampler from the matrix. The [ordinary input converter](LinearFiber/EffectiveInput.lean) and [auxiliary input converter](LinearFiber/EffectiveAuxInput.lean) supply the two classification branches. The [decision procedure](LinearFiber/EffectiveDecision.lean), [cost bounds](LinearFiber/EffectiveCost.lean) and [binary output routine](LinearFiber/EffectiveOutput.lean) are combined in [EffectiveMain](LinearFiber/EffectiveMain.lean). [EffectiveFinal](LinearFiber/EffectiveFinal.lean) supplies both input converters, discharging the remaining interface assumptions.

The results concern the formal machine and its cost semantics. Some enclosing definitions, including `mainMachine`, are marked `noncomputable`. Extraction to a standalone executable and its performance on physical hardware are outside the verification.

## Other results

All names below are relative to the `LinearFiber` namespace.

| Paper result | Lean declaration |
| --- | --- |
| Fixed integer matrix and fair-bit refinement, one draw | [`EffectiveFinal.effective_main`](LinearFiber/EffectiveFinal.lean#L328) |
| Repeated draws for the fixed matrix | [`EndToEndBank.ordinary_spec`](LinearFiber/EndToEndBank.lean#L617) |
| Fixed linear constraints, signed coordinates | [`MergedBank.Front.signed_machine`](LinearFiber/MergedBank.lean#L3994) |
| Fixed Presburger formula | [`MergedBank.Front.pres_machine`](LinearFiber/MergedBank.lean#L4001) |
| Repeated draws for constraints and formulas | [`MergedMany.signed_machine`](LinearFiber/MergedMany.lean#L425) and [`MergedMany.pres_machine`](LinearFiber/MergedMany.lean#L434) |

For repeated draws the code is indexed by the requested count $j$. The bounds are uniform in $j$ and include one deterministic preparation. These results do not establish a single machine that reads $j$ as part of its input. The applications use separate constructions. Their machine theorems do not establish effective generation of every branch table from a formula.
