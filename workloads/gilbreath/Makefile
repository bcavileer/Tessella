PREFIX ?= /usr/local
CC ?= cc
CFLAGS ?= -O2 -march=x86-64-v3

PROGRAMS = gil gilx sumq mc antidiag blocks sigma dense probe spike smallpart slope spmax family models search search3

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

install: all
	install -d "$(PREFIX)/bin"
	install -m 0555 $(PROGRAMS) "$(PREFIX)/bin/"
	install -m 0555 constants/run-shards.sh phase-b/deep-rows.sh "$(PREFIX)/bin/"
	install -m 0444 \
		constants/myci.py constants/sample7.py constants/mc/decay.py \
		phase-b/deep_rows.py phase-d/fit.py phase-e/orphans.py \
		meteors/meteors.py certificate/analyze.py "$(PREFIX)/bin/"

clean:
	rm -f $(PROGRAMS)

.PHONY: all install clean
