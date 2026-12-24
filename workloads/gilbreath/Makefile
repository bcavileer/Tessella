PREFIX ?= /usr/local
CC ?= cc
CFLAGS ?= -O2 -march=x86-64-v3

PROGRAMS = gil gilx sumq mc antidiag blocks sigma modfour functional dense probe spike smallpart slope spmax family models search search3
# What the shard runner's image holds: programs a shard, validator or gate runs.
# Everything else in PROGRAMS is a local research tool, built by `all` only.
SHARD_PROGRAMS = gil gilx sumq mc antidiag blocks sigma
SHARD_SCRIPTS = phase-b/deep_rows.py phase-b/antidiag-validate phase-b/antidiag-gate \
	phase-b/sigma-validate phase-b/sigma-gate

all: $(PROGRAMS)

gil: constants/gil.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

gilx: constants/gil.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -DEXACT $(LDFLAGS) -o $@ $< -lgmp

sumq: constants/sumq.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $< -lgmp

mc: constants/mc/mc.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

antidiag: phase-b/antidiag.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

blocks: phase-b/blocks.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

sigma: phase-b/sigma.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

modfour: phase-b/modfour.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

functional: phase-b/functional.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $< -lm

dense: phase-d/dense.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

probe: phase-d/probe.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $< -lm

spike: phase-d/spike.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

smallpart: phase-d/smallpart.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

slope: phase-d/slope.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

spmax: phase-d/spmax.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -fopenmp $(LDFLAGS) -o $@ $<

family: phase-d/family.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

models: phase-d/models.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $< -lm

search: witness/search.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

search3: witness/search3.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $<

install: $(SHARD_PROGRAMS)
	install -d "$(PREFIX)/bin"
	install -m 0555 $(SHARD_PROGRAMS) $(SHARD_SCRIPTS) "$(PREFIX)/bin/"
	install -m 0444 phase-b/antidiag_report.py phase-b/sigma_report.py "$(PREFIX)/bin/"

# Known-answer checks against the installed programs (run in the image by ops/Dockerfile).
check:
	python3 -B tests/check_installed.py "$(PREFIX)/bin"

clean:
	rm -f $(PROGRAMS)

.PHONY: all install check clean
