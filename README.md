# A slightly simpler counterexample to the polynomial Hirsch conjecture

This project is an attempt to clean up and clarify OpenAI's proof of the
polynomial Hirsch counterexample. Eugene Brevdo prepared this version with
GPT-6.2-Astra and a bit of Fable 5.2. The
[manuscript](pdf/a-self-contained-polynomial-hirsch-counterexample-journal.pdf)
contains the proof of the counterexample and Appendix B, which proves stronger
bounds for polytopes of prescribed dimension and facet count. The repository
includes the [TeX source](tex/) and the [Lean formalization](lean/README.md)
of these results.

## Build and verify

Run these commands from the project directory:

```sh
cd ~/code/hirsch/hirsch_counterexample_clarity
make cache  # Optional on the first run
make check
make pdf
```

- `make cache` downloads precompiled Mathlib dependencies to speed up the Lean build.
- `make check` builds the Lean project with warnings treated as errors and audits all local theorem declarations for unexpected axioms.
- `make pdf` builds the manuscript from `tex/` and writes the PDF to `pdf/`.
- `make` runs both `make check` and `make pdf`.

Use Git and Elan for the Lean targets. The first setup needs network access
to obtain the pinned Lean toolchain and Mathlib dependencies. The PDF target
uses `latexmk` and pdfLaTeX with AMS-LaTeX and TikZ.
