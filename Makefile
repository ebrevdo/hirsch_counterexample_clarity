LATEXMK ?= latexmk

MANUSCRIPT := a-self-contained-polynomial-hirsch-counterexample-journal.tex

.PHONY: all check pdf cache
all: check pdf

check:
	cd lean && ./check.sh --theorem

pdf:
	cd tex && $(LATEXMK) -pdf -halt-on-error -interaction=nonstopmode \
		-auxdir=.build -outdir=../pdf $(MANUSCRIPT)

# Fetch compiled Mathlib dependencies before the first check, if desired.
cache:
	cd lean && lake exe cache get
