# Requires the opam switch "refinedc" (RefinedC, Cerberus, Rocq, Iris).
UPSTREAM ?= ../contiki-ng/os/lib
FILES    := memset memb list memb_client
RUN      := opam exec --switch refinedc --set-switch --

.PHONY: all check source axioms
all: check source axioms

# Proves every function in src/lib.
check:
	@set -e; for f in $(FILES); do $(RUN) refinedc check src/lib/$$f.c | tail -1; done

# The verified sources are the upstream sources plus annotations.
source:
	@python3 -I tools/check_source.py $(UPSTREAM)

# Lists the axioms used by the proofs (needs "make check" first).
axioms:
	@$(RUN) python3 -I tools/axioms.py _build _build $(FILES)
