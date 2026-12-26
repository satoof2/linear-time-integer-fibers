# Linear-Time Exact Uniform Sampling on Integer Fibers

**Ayu Tukimiya** · [Read the paper (PDF)](main.pdf) · [LaTeX source](main.tex)

For a fixed integer matrix $A$, the paper gives an exact uniform sampler for finite nonempty sets of nonnegative integer solutions to $Ax=b$. After preprocessing $A$, the expected bit cost is linear in the binary length of $b$, including setup for that right-hand side.

## Lean formalization

The [verification guide](lean/README.md) gives the build commands and maps the paper’s results to Lean declarations. Start with [`LinearFiber.EffectiveFinal.effective_main`](lean/LinearFiber/EffectiveFinal.lean#L328) for the fixed-matrix theorem, including deterministic classification, exact sampling and the expected time and random-bit bounds.

## Build the paper

Run XeLaTeX twice from the repository root to populate the contents and resolve references.

```sh
xelatex main.tex
xelatex main.tex
```

## Experiments

The [experiments](experiments/) directory contains six Python scripts and their recorded JSON results. Each script uses the Python standard library and overwrites the adjacent `results.json` when run. Timing measurements depend on the machine.

```sh
python3 experiments/tables/experiment.py
```
