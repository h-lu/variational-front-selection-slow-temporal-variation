PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1798329600
export FORCE_SOURCE_DATE := 1
export PYTHONDONTWRITEBYTECODE := 1
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export MKL_NUM_THREADS := 1
export MPLCONFIGDIR := $(CURDIR)/build/mpl
export TMPDIR := $(CURDIR)/build/tmp

.PHONY: paper reading figures audit controls pdfcheck reprint reproduce rerun-pde dirs

paper: dirs
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build/tex main.tex
	@! grep -E 'Overfull|Warning:|Missing character:|pdfTeX warning|^!' build/tex/main.log

dirs:
	mkdir -p build/tex build/tmp build/mpl

reading: dirs
	$(PYTHON) -B code/article.py
	cmp notes/source-map.tsv build/source-map.tsv

figures: dirs
	$(PYTHON) -B code/figures.py --output build/redrawn
	cmp figures/prefix.pdf build/redrawn/prefix.pdf
	cmp figures/branches.pdf build/redrawn/branches.pdf

audit: dirs
	$(PYTHON) -B code/provenance.py
	$(PYTHON) -B code/check_identities.py
	$(PYTHON) -B code/check_rules.py
	$(PYTHON) -B code/check_example.py
	$(PYTHON) -B code/check_protocol.py

controls: dirs
	$(PYTHON) -B code/check_controls.py

pdfcheck: paper
	$(PYTHON) -B code/check_pdf.py

reprint: dirs
	$(PYTHON) -B code/check_grid.py
	$(PYTHON) -B code/reproduce.py

reproduce: audit reprint

rerun-pde: audit
	$(PYTHON) -B code/reproduce.py --pde
